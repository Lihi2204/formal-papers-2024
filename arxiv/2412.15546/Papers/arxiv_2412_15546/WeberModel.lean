module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2412_15546.LpSubdifferential

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The $q$-th-Powered $\ell_p$-Norm Weber Location Problem: Model and Singular Sets

Formalization of the objective function, $q$-th-root weights, singular hyperplanes, singular
coordinate and point index sets, de-singularized objective, gradients, de-singularity subgradient,
descent directions (including the soft-thresholded $p = q = 1$ repair using `Real.softThreshold`),
and coordinate-wise Weiszfeld operator on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.weberCost`, `weberCost_def`, `weberCost_nonneg`: weighted sum of
  $q$-th powers of $\ell_p$ distances.
- `Papers.arxiv_2412_15546.weightRoot`, `weightRoot_def`, `weightRoot_one`, `weightRoot_pos`,
  `weberCost_eq_sum_weightRoot_rpow`: $q$-th roots $\eta_i = \xi_i^{1/q}$ and reformulated cost.
- `Papers.arxiv_2412_15546.singularSet`, `singularSet_def`, `mem_singularSet_iff`,
  `data_mem_singularSet`, `isClosed_singularSet`: union of coordinate singular hyperplanes
  $\mathcal{S}_p$.
- `Papers.arxiv_2412_15546.singularDims`, `singularDims_def`, `mem_singularDims_iff`,
  `singularPoints`, `singularPoints_def`, `mem_singularPoints_iff`,
  `not_mem_singularSet_iff_singularPoints_eq_empty`, `singularPoints_eq_empty_of_notMem`:
  singular coordinate and point index sets $U_i(y)$ and $V_t(y)$.
- `Papers.arxiv_2412_15546.desingCost`, `desingCost_def`, `desingCost_eq_weberCost`:
  de-singularized objective $D_{p,q}$ matching `weberCost` for `0 < p`.
- `Papers.arxiv_2412_15546.weberGrad`, `weberGrad_def`, `weberGrad_apply`, `desingSubgrad`,
  `desingSubgrad_def`, `desingSubgrad_apply`, `desingSubgrad_eq_weberGrad_of_notMem`: full
  gradient $\nabla C_{p,q}$ and de-singularity subgradient $\nabla D_{p,q}$.
- `Papers.arxiv_2412_15546.singularWeightSum`, `singularWeightSum_def`,
  `singularWeightSum_nonneg`, `mul_real_softThreshold_sub_abs`, `desingDir`, `desingDir_def`,
  `desingDir_of_data`, `desingDir_of_not_data_or_ne_one`, `repairedDesingDir`,
  `repairedDesingDir_def`, `repairedDesingDir_one_one_apply`,
  `repairedDesingDir_eq_desingDir_of_one_lt_p`: singular weight sums, soft-thresholding identity,
  the source descent direction $\mathscr{D}_{p,q}$, and its $p = q = 1$ variant.
- `Papers.arxiv_2412_15546.weiszfeldCoordWeight`, `weiszfeldCoordWeight_def`,
  `weiszfeldCoordWeight_pos`, `sum_weiszfeldCoordWeight_pos`, `weiszfeldOp`,
  `weiszfeldOp_def`, `weiszfeldOp_apply`: coordinate-wise Weiszfeld weights and operator
  $\mathbf{T}_{p,q}$.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 1: `weberCost`,
    `weberGrad`, `singularSet`.
  - Section 3: `weightRoot`.
  - Section 3.1: `weiszfeldCoordWeight`, `weiszfeldOp`.
  - Section 3.2: `singularDims`, `singularPoints`, `desingCost`, `desingSubgrad`,
    `singularWeightSum`, `desingDir`.

## Formalization Notes

- For $p = q = 1$, Eq. (11) sets $\mathscr{D}_{1,1}(\mathbf{y}) =
  \nabla D_{1,1}(\mathbf{y})$, which can fail to define a descent direction at non-minimal singular
  points where $|(\nabla D_{1,1}(\mathbf{y}))^{(t)}| < a^{(t)}$ on some coordinate while
  exceeding $a^{(t')}$ on another; `Papers.arxiv_2412_15546.repairedDesingDir` records the
  coordinate-wise soft-thresholded direction using `Real.softThreshold` and `singularWeightSum`.
- In `desingCost_eq_weberCost`, the mathematically superfluous positivity hypothesis `0 < q` is
  omitted.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Objective, Weight Roots, and Singular Hyperplanes -/

section ModelDefinitions

/-- The objective function $C_{p,q}(y) = \sum_{i=1}^m \xi_i \|y - x_i\|_p^q$ for the
$q$-th-powered $\ell_p$-norm Weber location problem. -/
noncomputable def weberCost {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, ξ i * lpNorm p (y - x i) ^ q

/-- Definitional unfolding of `weberCost`. -/
theorem weberCost_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    weberCost p q x ξ y = ∑ i : Fin m, ξ i * lpNorm p (y - x i) ^ q := by
  rfl

/-- `weberCost` is nonnegative whenever all weights `ξ i` are nonnegative. -/
theorem weberCost_nonneg {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weberCost p q x ξ y := by
  rw [weberCost_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ i) (Real.rpow_nonneg (lpNorm_nonneg p _) q)

/-- The $q$-th root $\eta_i = \xi_i^{1/q}$ of the weight $\xi_i$. -/
noncomputable def weightRoot {m : ℕ} (q : ℝ) (ξ : Fin m → ℝ) (i : Fin m) : ℝ :=
  ξ i ^ (1 / q)

/-- Definitional unfolding of `weightRoot`. -/
theorem weightRoot_def {m : ℕ} (q : ℝ) (ξ : Fin m → ℝ) (i : Fin m) :
    weightRoot q ξ i = ξ i ^ (1 / q) := by
  rfl

/-- At `q = 1`, `weightRoot 1 ξ i` equals `ξ i`. -/
@[simp, grind =]
theorem weightRoot_one {m : ℕ} (ξ : Fin m → ℝ) (i : Fin m) : weightRoot 1 ξ i = ξ i := by
  simp [weightRoot_def]

/-- `weightRoot q ξ i` is strictly positive whenever `0 < ξ i`. -/
theorem weightRoot_pos {m : ℕ} (q : ℝ) {ξ : Fin m → ℝ} {i : Fin m} (hξ : 0 < ξ i) :
    0 < weightRoot q ξ i :=
  Real.rpow_pos_of_pos hξ _

/-- Reformulation of `weberCost` in terms of `weightRoot q ξ i ^ q` when `q ≠ 0` and
`∀ i, 0 ≤ ξ i`. -/
theorem weberCost_eq_sum_weightRoot_rpow {m d : ℕ} {p q : ℝ} (hq : q ≠ 0)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i)
    (y : EuclideanSpace ℝ (Fin d)) :
    weberCost p q x ξ y = ∑ i : Fin m, weightRoot q ξ i ^ q * lpNorm p (y - x i) ^ q := by
  rw [weberCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightRoot_def, ← Real.rpow_mul (hξ i), one_div_mul_cancel hq, Real.rpow_one]

/-- The singular hyperplane union
$\mathcal{S}_p = \{y \mid \exists i\, t,\, y^{(t)} = x_i^{(t)}\}$. -/
def singularSet {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ i : Fin m, ∃ t : Fin d, y t = x i t}

/-- Definitional unfolding of `singularSet`. -/
theorem singularSet_def {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    singularSet x = {y | ∃ i : Fin m, ∃ t : Fin d, y t = x i t} := by
  rfl

/-- Membership characterization for `singularSet`. -/
@[simp, grind =]
theorem mem_singularSet_iff {m d : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ singularSet x ↔ ∃ i : Fin m, ∃ t : Fin d, y t = x i t := by
  rfl

/-- Every data point `x i` belongs to `singularSet x` when `0 < d`. -/
theorem data_mem_singularSet {m d : ℕ} (hd : 0 < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : x i ∈ singularSet x :=
  ⟨i, ⟨0, hd⟩, rfl⟩

/-- `singularSet x` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_singularSet {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsClosed (singularSet x) := by
  have hset : singularSet x =
      ⋃ i : Fin m, ⋃ t : Fin d, {y : EuclideanSpace ℝ (Fin d) | y t = x i t} := by
    ext y
    simp
  rw [hset]
  refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun t ↦ ?_
  exact isClosed_eq (PiLp.continuous_apply 2 _ t) continuous_const

/-- The set $U_i(y)$ of coordinates where `y` coincides with the $i$-th data point `x i`. -/
noncomputable def singularDims {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun t ↦ y t = x i t

/-- Definitional unfolding of `singularDims`. -/
theorem singularDims_def {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    singularDims x y i = by classical exact Finset.univ.filter fun t ↦ y t = x i t := by
  rfl

/-- Membership characterization for `singularDims`. -/
@[simp, grind =]
theorem mem_singularDims_iff {m d : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {i : Fin m} {t : Fin d} :
    t ∈ singularDims x y i ↔ y t = x i t := by
  classical
  rw [singularDims_def, Finset.mem_filter]
  simp

/-- The set $V_t(y)$ of data indices whose $t$-th coordinate agrees with `y t`. -/
noncomputable def singularPoints {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i ↦ y t = x i t

/-- Definitional unfolding of `singularPoints`. -/
theorem singularPoints_def {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    singularPoints x y t = by classical exact Finset.univ.filter fun i ↦ y t = x i t := by
  rfl

/-- Membership characterization for `singularPoints`. -/
@[simp, grind =]
theorem mem_singularPoints_iff {m d : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {t : Fin d} {i : Fin m} :
    i ∈ singularPoints x y t ↔ y t = x i t := by
  classical
  rw [singularPoints_def, Finset.mem_filter]
  simp

/-- A point avoids `singularSet x` if and only if `singularPoints x y t` is empty for every
coordinate `t`. -/
theorem not_mem_singularSet_iff_singularPoints_eq_empty {m d : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d)} :
    y ∉ singularSet x ↔ ∀ t : Fin d, singularPoints x y t = ∅ := by
  rw [mem_singularSet_iff, not_exists]
  simp only [not_exists, Finset.eq_empty_iff_forall_notMem, mem_singularPoints_iff]
  exact forall_comm

/-- If `y ∉ singularSet x`, then `singularPoints x y t = ∅` for every coordinate `t`. -/
theorem singularPoints_eq_empty_of_notMem {m d : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x) (t : Fin d) :
    singularPoints x y t = ∅ :=
  not_mem_singularSet_iff_singularPoints_eq_empty.1 hy t

end ModelDefinitions

/-! ### De-singularity Objective, Gradients, and Descent Directions -/

section Desingularization

/-- The de-singularized objective $D_{p,q}(y)$ obtained by omitting coordinates in
`singularDims x y i`. -/
noncomputable def desingCost {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, ξ i * (∑ t ∈ (singularDims x y i)ᶜ, |y t - x i t| ^ p) ^ (q / p)

/-- Definitional unfolding of `desingCost`. -/
theorem desingCost_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    desingCost p q x ξ y =
      ∑ i : Fin m, ξ i * (∑ t ∈ (singularDims x y i)ᶜ, |y t - x i t| ^ p) ^ (q / p) := by
  rfl

/-- For `0 < p`, `desingCost` coincides pointwise with `weberCost`. -/
theorem desingCost_eq_weberCost {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    desingCost p q x ξ y = weberCost p q x ξ y := by
  rw [desingCost_def, weberCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ t ∈ (singularDims x y i)ᶜ, |y t - x i t| ^ p = ∑ t : Fin d, |y t - x i t| ^ p := by
    rw [← Finset.sum_add_sum_compl (singularDims x y i) fun t ↦ |y t - x i t| ^ p]
    have hzero : ∑ t ∈ singularDims x y i, |y t - x i t| ^ p = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [mem_singularDims_iff] at ht
      simp [ht, hp.ne']
    rw [hzero, zero_add]
  rw [hsum, lpNorm_eq_sum hp, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_eq_div]
  rfl

/-- The formal gradient $\nabla C_{p,q}(y)$ of the Weber objective away from `singularSet x`. -/
noncomputable def weberGrad {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦
    ∑ i : Fin m, q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t)

/-- Definitional unfolding of `weberGrad`. -/
theorem weberGrad_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    weberGrad p q x ξ y = WithLp.toLp 2 fun t ↦
      ∑ i : Fin m,
        q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t) := by
  rfl

/-- Coordinate evaluation of `weberGrad`. -/
@[simp, grind =]
theorem weberGrad_apply {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    weberGrad p q x ξ y t =
      ∑ i : Fin m,
        q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t) := by
  rfl

/-- The de-singularity subgradient $\nabla D_{p,q}(y)$, obtained by summing each coordinate `t`
over `(singularPoints x y t)ᶜ`. -/
noncomputable def desingSubgrad {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦
    ∑ i ∈ (singularPoints x y t)ᶜ,
      q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t)

/-- Definitional unfolding of `desingSubgrad`. -/
theorem desingSubgrad_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    desingSubgrad p q x ξ y = WithLp.toLp 2 fun t ↦
      ∑ i ∈ (singularPoints x y t)ᶜ,
        q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t) := by
  rfl

/-- Coordinate evaluation of `desingSubgrad`. -/
@[simp, grind =]
theorem desingSubgrad_apply {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    desingSubgrad p q x ξ y t =
      ∑ i ∈ (singularPoints x y t)ᶜ,
        q * ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t) := by
  rfl

/-- Outside `singularSet x`, `desingSubgrad` agrees with `weberGrad`. -/
theorem desingSubgrad_eq_weberGrad_of_notMem {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ singularSet x) :
    desingSubgrad p q x ξ y = weberGrad p q x ξ y := by
  ext t
  rw [desingSubgrad_apply, weberGrad_apply, singularPoints_eq_empty_of_notMem hy t,
    Finset.compl_empty]

/-- The singular weight sum $a^{(t)} = \sum_{i \in V_t(y)} \eta_i$ on coordinate `t`. -/
noncomputable def singularWeightSum {m d : ℕ} (q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) : ℝ :=
  ∑ i ∈ singularPoints x y t, weightRoot q ξ i

/-- Definitional unfolding of `singularWeightSum`. -/
theorem singularWeightSum_def {m d : ℕ} (q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    singularWeightSum q x ξ y t = ∑ i ∈ singularPoints x y t, weightRoot q ξ i := by
  rfl

/-- `singularWeightSum` is nonnegative whenever all weights `ξ i` are nonnegative. -/
theorem singularWeightSum_nonneg {m d : ℕ} (q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    0 ≤ singularWeightSum q x ξ y t := by
  rw [singularWeightSum_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hξ i) _

/-- Exact identity relating `Real.softThreshold a g` (for `0 ≤ a`) to `g * s - a * |s|`
(equivalently `(-g) * s + a * |s| = -s ^ 2`). -/
theorem mul_real_softThreshold_sub_abs {a : ℝ} (ha : 0 ≤ a) (g : ℝ) :
    g * Real.softThreshold a g - a * |Real.softThreshold a g| = (Real.softThreshold a g) ^ 2 := by
  rcases le_or_gt |g| a with hle | hgt
  · rw [Real.softThreshold_of_abs_le hle]
    simp
  · rcases lt_abs.1 hgt with hpos | hneg
    · rw [Real.softThreshold_of_ge ha hpos.le, abs_of_pos (sub_pos.2 hpos)]
      ring
    · have hlt : g ≤ -a := by linarith
      rw [Real.softThreshold_of_le_neg ha hlt, abs_of_neg (by linarith)]
      ring

/-- The de-singularity direction $\mathscr{D}_{p,q}(y)$:
at a data point $y \in \mathrm{range}(x)$ with $q = 1$ and $1 < p < 2$, it applies the element-wise
signed power with exponent $(p / (p - 1)) / p = 1 / (p - 1)$ to `desingSubgrad`; otherwise it
returns `desingSubgrad`. -/
noncomputable def desingDir {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if q = 1 ∧ 1 < p ∧ p < 2 ∧ y ∈ Set.range x then
    signedRpowVec ((p / (p - 1)) / p) (desingSubgrad p q x ξ y)
  else desingSubgrad p q x ξ y

/-- Definitional unfolding of `desingDir`. -/
theorem desingDir_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    desingDir p q x ξ y = by
      classical
      exact if q = 1 ∧ 1 < p ∧ p < 2 ∧ y ∈ Set.range x then
        signedRpowVec ((p / (p - 1)) / p) (desingSubgrad p q x ξ y)
      else desingSubgrad p q x ξ y := by
  rfl

/-- Evaluation of `desingDir` at a data point when `q = 1` and `1 < p < 2`. -/
theorem desingDir_of_data {m d : ℕ} {p q : ℝ} (hq : q = 1) (hp1 : 1 < p) (hp2 : p < 2)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Set.range x) :
    desingDir p q x ξ y = signedRpowVec ((p / (p - 1)) / p) (desingSubgrad p q x ξ y) := by
  classical
  rw [desingDir_def, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot ⟨hq, hp1, hp2, hy⟩)

/-- Evaluation of `desingDir` away from data points or when `q ≠ 1`. -/
theorem desingDir_of_not_data_or_ne_one {m d : ℕ} {p q : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (ξ : Fin m → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (h : y ∉ Set.range x ∨ q ≠ 1) :
    desingDir p q x ξ y = desingSubgrad p q x ξ y := by
  classical
  rw [desingDir_def, ite_eq_right_iff]
  rintro ⟨hq, -, -, hy⟩
  exact False.elim (h.elim (fun hny ↦ hny hy) (fun hnq ↦ hnq hq))

/-- Repaired de-singularity descent direction: for `p = 1 ∧ q = 1`, applies coordinate-wise
`Real.softThreshold` with threshold `singularWeightSum 1 x ξ y t` to `desingSubgrad 1 1 x ξ y t`,
and otherwise coincides with `desingDir`. -/
noncomputable def repairedDesingDir {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if p = 1 ∧ q = 1 then
    WithLp.toLp 2 fun t ↦
      Real.softThreshold (singularWeightSum 1 x ξ y t) (desingSubgrad 1 1 x ξ y t)
  else desingDir p q x ξ y

/-- Definitional unfolding of `repairedDesingDir`. -/
theorem repairedDesingDir_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    repairedDesingDir p q x ξ y = by
      classical
      exact if p = 1 ∧ q = 1 then
        WithLp.toLp 2 fun t ↦
          Real.softThreshold (singularWeightSum 1 x ξ y t) (desingSubgrad 1 1 x ξ y t)
      else desingDir p q x ξ y := by
  rfl

/-- Coordinate evaluation of `repairedDesingDir` at `p = 1`, `q = 1`. -/
@[simp, grind =]
theorem repairedDesingDir_one_one_apply {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    repairedDesingDir 1 1 x ξ y t =
      Real.softThreshold (singularWeightSum 1 x ξ y t) (desingSubgrad 1 1 x ξ y t) := by
  classical
  rw [repairedDesingDir_def]
  simp

/-- For `1 < p`, `repairedDesingDir` agrees with `desingDir`. -/
theorem repairedDesingDir_eq_desingDir_of_one_lt_p {m d : ℕ} {p : ℝ} (hp : 1 < p) (q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    repairedDesingDir p q x ξ y = desingDir p q x ξ y := by
  classical
  rw [repairedDesingDir_def, ite_eq_right_iff]
  rintro ⟨rfl, -⟩
  exact False.elim (lt_irrefl _ hp)

end Desingularization

/-! ### Weiszfeld Weights and Operator -/

section Weiszfeld

/-- Coordinate-wise Weiszfeld weight $\xi_i \|y - x_i\|_p^{q-p} |y^{(t)} - x_i^{(t)}|^{p-2}$. -/
noncomputable def weiszfeldCoordWeight {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (t : Fin d) (i : Fin m) : ℝ :=
  ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2)

/-- Definitional unfolding of `weiszfeldCoordWeight`. -/
theorem weiszfeldCoordWeight_def {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (t : Fin d) (i : Fin m) :
    weiszfeldCoordWeight p q x ξ y t i =
      ξ i * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) := by
  rfl

/-- `weiszfeldCoordWeight p q x ξ y t i` is strictly positive whenever `0 < p`, `0 < ξ i`, and
`y t ≠ x i t`. -/
theorem weiszfeldCoordWeight_pos {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {i : Fin m} (hξ : 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} {t : Fin d} (ht : y t ≠ x i t) :
    0 < weiszfeldCoordWeight p q x ξ y t i := by
  have hne : y - x i ≠ 0 := by
    intro hzero
    apply ht
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v t) hzero
    simpa [PiLp.sub_apply, sub_eq_zero] using hcoord
  have hnorm : 0 < lpNorm p (y - x i) := (lpNorm_pos_iff hp).2 hne
  have habs : 0 < |y t - x i t| := abs_pos.2 (sub_ne_zero.2 ht)
  rw [weiszfeldCoordWeight_def]
  exact mul_pos (mul_pos hξ (Real.rpow_pos_of_pos hnorm _)) (Real.rpow_pos_of_pos habs _)

/-- The sum of coordinate-wise Weiszfeld weights over `i : Fin m` is strictly positive when
`0 < p`, `0 < m`, `∀ i, 0 < ξ i`, and `y ∉ singularSet x`. -/
theorem sum_weiszfeldCoordWeight_pos {m d : ℕ} {p : ℝ} (hp : 0 < p) (q : ℝ) (hm : 0 < m)
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x) (t : Fin d) :
    0 < ∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i := by
  have hpos : ∀ i : Fin m, 0 < weiszfeldCoordWeight p q x ξ y t i := fun i ↦
    weiszfeldCoordWeight_pos hp q (hξ i) (fun ht ↦ hy ⟨i, t, ht⟩)
  exact Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- The Weiszfeld operator $\mathbf{T}_{p,q}$ for nonsingular iterates `y ∉ singularSet x`. -/
noncomputable def weiszfeldOp {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦
    (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) /
      (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i)

/-- Definitional unfolding of `weiszfeldOp`. -/
theorem weiszfeldOp_def {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    weiszfeldOp p q x ξ y = WithLp.toLp 2 fun t ↦
      (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) /
        (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) := by
  rfl

/-- Coordinate evaluation of `weiszfeldOp`. -/
@[simp, grind =]
theorem weiszfeldOp_apply {m d : ℕ} (p q : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    weiszfeldOp p q x ξ y t =
      (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i * x i t) /
        (∑ i : Fin m, weiszfeldCoordWeight p q x ξ y t i) := by
  rfl

end Weiszfeld

end Papers.arxiv_2412_15546
