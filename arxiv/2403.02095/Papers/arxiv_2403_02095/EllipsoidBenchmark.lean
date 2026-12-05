module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Spectrahedron

/-!
# Brändén Matrix Sizes and $k$-Ellipsoid Conic Benchmarks

This module formalizes, under standard Lean axioms, the elementary symmetric spectrahedral matrix
size bounds and the $k$-ellipsoid conic optimization benchmark family from Klingler and Netzer,
*Homotopy Methods for Convex Optimization* (`arXiv:2403.02095`):

1. **Brändén matrix sizes**: `brandenMatrixSize`, falling-factorial form, exponential-factorial
   lower bound, exact benchmark table values, and the `n = 8, k = 4` cell discrepancy witness
   `brandenMatrixSize_four_eight_ne_5861`.
2. **$k$-Ellipsoids**: `kEllipsoid`, convexity, compactness (`k ≠ 0`), second-order cone lift,
   `figure4Foci`, interiority of the origin, and the Nie–Parrilo–Sturmfels
   `(n + 1) ^ k × (n + 1) ^ k` Kronecker-sum linear matrix inequality (`focalPencilBlock`,
   `kEllipsoidKroneckerSum`, `kEllipsoidLmiMatrix`, `Matrix.lmiEval` pencil form, membership,
   spectrahedron preimage identity, and semidefinite maximization equivalence).

## Main declarations

- `brandenMatrixSize`, `brandenMatrixSize_eq_sum_descFactorial`, `le_brandenMatrixSize`,
  `brandenMatrixSize_table_pred`, `brandenMatrixSize_table_half`,
  `brandenMatrixSize_four_eight_ne_5861`.
- `kEllipsoid`, `convex_kEllipsoid`, `isCompact_kEllipsoid`, `kEllipsoid_iff_socp_lift`,
  `figure4Foci`, `zero_mem_interior_kEllipsoid_figure4`, `focalPencilBlock`,
  `card_kEllipsoidIndex`, `kEllipsoidKroneckerSum`, `kEllipsoidLmiMatrix`, `kEllipsoidLmiH₀`,
  `kEllipsoidLmiH`, `kEllipsoidLmiMatrix_eq_lmiEval`,
  `setOf_posSemidef_kEllipsoidLmiMatrix_eq_preimage_spectrahedron`,
  `mem_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix`, `kEllipsoid_eq_preimage_spectrahedron`,
  `isMaxOn_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix`.

## Source correspondence

From `main.tex` (`arXiv:2403.02095`):
- `\label{ssec:hyperbolicProgramming}`, `\label{tab:matrixSize_elementary_symmetric}`:
  `brandenMatrixSize`, `brandenMatrixSize_eq_sum_descFactorial`, `le_brandenMatrixSize`,
  `brandenMatrixSize_table_pred`, `brandenMatrixSize_table_half`,
  `brandenMatrixSize_four_eight_ne_5861`.
- `\label{ssec:kellipsoid}`, `\label{eq:ellipsoid_optimization}`, `\label{eq:k-ellipse_equation}`,
  `\label{eq:kellipse_as_spectrahedron}`, `\label{eq:kellipse_sdp}`, `\label{fig:my_label}`:
  `kEllipsoid`, `convex_kEllipsoid`, `isCompact_kEllipsoid`, `kEllipsoid_iff_socp_lift`,
  `figure4Foci`, `zero_mem_interior_kEllipsoid_figure4`, `focalPencilBlock`,
  `card_kEllipsoidIndex`, `kEllipsoidKroneckerSum`, `kEllipsoidLmiMatrix`, `kEllipsoidLmiH₀`,
  `kEllipsoidLmiH`, `kEllipsoidLmiMatrix_eq_lmiEval`,
  `setOf_posSemidef_kEllipsoidLmiMatrix_eq_preimage_spectrahedron`,
  `mem_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix`, `kEllipsoid_eq_preimage_spectrahedron`,
  `isMaxOn_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix`.
-/

public section

namespace Papers.arxiv_2403_02095

/-! ### Brändén Spectrahedral Matrix Sizes for Elementary Symmetric Polynomials -/

section BrandenMatrixSize

/-- Matrix size $s(k, n) = \sum_{i=0}^{k-1} \binom{n+1}{i} i!$ of Brändén's spectrahedral
representation of the rigidly convex set of the degree-$k$ elementary symmetric polynomial in
`n + 1` variables. -/
def brandenMatrixSize (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (n + 1).choose i * i.factorial

lemma brandenMatrixSize_def (k n : ℕ) :
    brandenMatrixSize k n = ∑ i ∈ Finset.range k, (n + 1).choose i * i.factorial := by rfl

/-- Falling-factorial identity for `brandenMatrixSize`: each summand `(n + 1).choose i * i!` counts
injective words of length `i` over an alphabet of size `n + 1`. -/
theorem brandenMatrixSize_eq_sum_descFactorial (k n : ℕ) :
    brandenMatrixSize k n = ∑ i ∈ Finset.range k, Nat.descFactorial (n + 1) i := by
  simp_rw [brandenMatrixSize_def, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- Exponential-factorial lower bound
`((n + 1) / (k - 1)) ^ (k - 1) * (k - 1)! ≤ brandenMatrixSize k n` for `2 ≤ k` and
`k - 1 ≤ n + 1`. -/
theorem le_brandenMatrixSize {k n : ℕ} (hk : 2 ≤ k) (hkn : k - 1 ≤ n + 1) :
    ((n + 1 : ℝ) / (k - 1 : ℝ)) ^ (k - 1) * ((k - 1).factorial : ℝ) ≤
      (brandenMatrixSize k n : ℝ) := by
  let m : ℕ := n + 1
  let j : ℕ := k - 1
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hprod : m ^ j * j.factorial ≤ m.descFactorial j * j ^ j := by
    have hind : ∀ s : ℕ, (∏ t ∈ Finset.range s, (m * (j - t))) ≤
        ∏ t ∈ Finset.range s, ((m - t) * j) := by
      intro s; induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine Nat.mul_le_mul ih ?_
        rw [Nat.mul_sub, Nat.sub_mul, mul_comm s j]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right s hkn) (m * j)
    have hj_fac : j.factorial = ∏ t ∈ Finset.range j, (j - t) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    simpa [Finset.prod_mul_distrib, ← hj_fac, ← Nat.descFactorial_eq_prod_range] using hind j
  have hle : m.descFactorial j ≤ brandenMatrixSize k n := by
    rw [brandenMatrixSize_eq_sum_descFactorial]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [show (k - 1 : ℝ) = (j : ℝ) by dsimp [j]; rw [Nat.cast_sub (by omega), Nat.cast_one],
    show (n + 1 : ℝ) = (m : ℝ) by dsimp [m]; push_cast; rfl, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hjpos j)]
  exact_mod_cast hprod.trans (Nat.mul_le_mul_right (j ^ j) hle)

/-- Exact values of `brandenMatrixSize (n - 1) n` for `n = 3, …, 8` (first benchmark row). -/
theorem brandenMatrixSize_table_pred :
    brandenMatrixSize (3 - 1) 3 = 5 ∧ brandenMatrixSize (4 - 1) 4 = 26 ∧
    brandenMatrixSize (5 - 1) 5 = 157 ∧ brandenMatrixSize (6 - 1) 6 = 1100 ∧
    brandenMatrixSize (7 - 1) 7 = 8801 ∧ brandenMatrixSize (8 - 1) 8 = 79210 := by
  simp only [brandenMatrixSize_def]; decide

/-- Exact values of `brandenMatrixSize ((n + 1) / 2) n` for `n = 3, …, 8` (second benchmark row;
note `brandenMatrixSize ((8 + 1) / 2) 8 = brandenMatrixSize 4 8 = 586`). -/
theorem brandenMatrixSize_table_half :
    brandenMatrixSize ((3 + 1) / 2) 3 = 5 ∧ brandenMatrixSize ((4 + 1) / 2) 4 = 6 ∧
    brandenMatrixSize ((5 + 1) / 2) 5 = 37 ∧ brandenMatrixSize ((6 + 1) / 2) 6 = 50 ∧
    brandenMatrixSize ((7 + 1) / 2) 7 = 401 ∧ brandenMatrixSize ((8 + 1) / 2) 8 = 586 := by
  simp only [brandenMatrixSize_def]; decide

/-- For `n = 8` and `k = (8 + 1) / 2 = 4`, the Brändén spectrahedral matrix size equals `586` and
in particular does not equal `5861`. -/
theorem brandenMatrixSize_four_eight_ne_5861 :
    brandenMatrixSize ((8 + 1) / 2) 8 = 586 ∧ brandenMatrixSize ((8 + 1) / 2) 8 ≠ 5861 := by
  simp only [brandenMatrixSize_def]; decide

end BrandenMatrixSize

/-! ### $k$-Ellipsoids -/

section KEllipsoid

/-- The $k$-ellipsoid $\{x \in \mathbb{R}^n \mid \sum_{i=1}^k \|x - u_i\|_2 \le r\}$ with focal
points `u : Fin k → EuclideanSpace ℝ (Fin n)` and radius parameter `r : ℝ`. -/
def kEllipsoid {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∑ i : Fin k, ‖x - u i‖ ≤ r}

lemma kEllipsoid_def {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    kEllipsoid u r = {x | ∑ i : Fin k, ‖x - u i‖ ≤ r} := by rfl

@[simp, grind =] lemma mem_kEllipsoid_iff {k n : ℕ} {u : Fin k → EuclideanSpace ℝ (Fin n)}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ kEllipsoid u r ↔ ∑ i : Fin k, ‖x - u i‖ ≤ r := by rfl

/-- Every $k$-ellipsoid `kEllipsoid u r` is convex in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_kEllipsoid {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Convex ℝ (kEllipsoid u r) := fun x hx y hy a b ha hb hab ↦ by
  rw [mem_kEllipsoid_iff] at hx hy ⊢
  have hterm : ∀ i : Fin k, ‖a • x + b • y - u i‖ ≤ a * ‖x - u i‖ + b * ‖y - u i‖ := fun i ↦ by
    have hsp : a • x + b • y - u i = a • (x - u i) + b • (y - u i) := by
      calc a • x + b • y - u i = a • x + b • y - (a + b) • u i := by rw [hab, one_smul]
        _ = a • (x - u i) + b • (y - u i) := by rw [add_smul, smul_sub, smul_sub]; abel
    simpa [hsp, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • (x - u i)) (b • (y - u i))
  calc ∑ i : Fin k, ‖a • x + b • y - u i‖
    _ ≤ a * (∑ i : Fin k, ‖x - u i‖) + b * (∑ i : Fin k, ‖y - u i‖) := by
        simpa [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun i _ ↦ hterm i
    _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Every $k$-ellipsoid with at least one focal point (`[NeZero k]`) is compact in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_kEllipsoid {k n : ℕ} [NeZero k]
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsCompact (kEllipsoid u r) := by
  have hclosed : IsClosed (kEllipsoid u r) := by
    rw [kEllipsoid_def]
    exact isClosed_Iic.preimage (by fun_prop : Continuous fun x ↦ ∑ i : Fin k, ‖x - u i‖)
  have hsub : kEllipsoid u r ⊆ Metric.closedBall (u 0) r := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (Finset.single_le_sum (fun i _ ↦ norm_nonneg (x - u i)) (Finset.mem_univ 0)).trans hx
  exact (isCompact_closedBall (u 0) r).of_isClosed_subset hclosed hsub

/-- Exact second-order cone lift of `kEllipsoid u r`: `x ∈ kEllipsoid u r` if and only if there
exist slack variables `s : Fin k → ℝ` satisfying `∑ i, s i ≤ r` and `‖x - u i‖ ≤ s i` for all
`i : Fin k`. -/
theorem kEllipsoid_iff_socp_lift {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ kEllipsoid u r ↔
      ∃ s : Fin k → ℝ, (∑ i : Fin k, s i ≤ r) ∧ ∀ i : Fin k, ‖x - u i‖ ≤ s i := by
  rw [mem_kEllipsoid_iff]
  exact ⟨fun hx ↦ ⟨fun i ↦ ‖x - u i‖, hx, fun _ ↦ le_rfl⟩,
    fun ⟨s, hsum, hle⟩ ↦ (Finset.sum_le_sum fun i _ ↦ hle i).trans hsum⟩

/-- The three planar focal points `(-2, 0)`, `(2, 0)`, and `(6, 0)` of the benchmark 3-ellipse. -/
def figure4Foci : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-2, 0]
  | 1 => WithLp.toLp 2 ![2, 0]
  | 2 => WithLp.toLp 2 ![6, 0]

lemma figure4Foci_def : figure4Foci = fun
    | 0 => WithLp.toLp 2 ![-2, 0]
    | 1 => WithLp.toLp 2 ![2, 0]
    | 2 => WithLp.toLp 2 ![6, 0] := by rfl

@[simp, grind =] lemma figure4Foci_zero : figure4Foci 0 = WithLp.toLp 2 ![-2, 0] := by rfl
@[simp, grind =] lemma figure4Foci_one : figure4Foci 1 = WithLp.toLp 2 ![2, 0] := by rfl
@[simp, grind =] lemma figure4Foci_two : figure4Foci 2 = WithLp.toLp 2 ![6, 0] := by rfl

private lemma norm_toLp_two_zero (a : ℝ) :
    ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have hsq : ‖(WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- The origin `0` lies in the topological interior of the planar 3-ellipse with focal points
`(-2, 0)`, `(2, 0)`, `(6, 0)` and radius `12`, since the focal distance sum at `0` is `10 < 12`. -/
theorem zero_mem_interior_kEllipsoid_figure4 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (kEllipsoid figure4Foci 12) := by
  refine mem_interior.mpr ⟨{x | ∑ i : Fin 3, ‖x - figure4Foci i‖ < 12},
    fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx),
    isOpen_Iio.preimage (by fun_prop : Continuous fun x ↦ ∑ i : Fin 3, ‖x - figure4Foci i‖), ?_⟩
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, zero_sub, norm_neg, figure4Foci_zero,
    figure4Foci_one, figure4Foci_two, norm_toLp_two_zero]
  norm_num

/-- Symmetric `(n + 1) × (n + 1)` border block $N_j(x)$ on `Option (Fin n)` with `(none, some i)`
and `(some i, none)` equal to `(u₀ - x).ofLp i` and all other entries `0`. -/
def focalPencilBlock {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  Matrix.of fun p q ↦ match p, q with
    | none, some i => (u₀ - x).ofLp i | some i, none => (u₀ - x).ofLp i | _, _ => 0

lemma focalPencilBlock_def {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n)) :
    focalPencilBlock u₀ x = Matrix.of fun p q ↦ match p, q with
      | none, some i => (u₀ - x).ofLp i | some i, none => (u₀ - x).ofLp i | _, _ => 0 := by rfl

@[simp, grind =] lemma focalPencilBlock_none_none {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n)) :
    focalPencilBlock u₀ x none none = 0 := by rfl
@[simp, grind =] lemma focalPencilBlock_none_some {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : focalPencilBlock u₀ x none (some i) = (u₀ - x).ofLp i := by rfl
@[simp, grind =] lemma focalPencilBlock_some_none {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : focalPencilBlock u₀ x (some i) none = (u₀ - x).ofLp i := by rfl
@[simp, grind =] lemma focalPencilBlock_some_some {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n))
    (i l : Fin n) : focalPencilBlock u₀ x (some i) (some l) = 0 := by rfl

/-- Cardinality of the Kronecker-sum index type `Fin k → Option (Fin n)` is `(n + 1) ^ k`. -/
theorem card_kEllipsoidIndex (k n : ℕ) :
    Fintype.card (Fin k → Option (Fin n)) = (n + 1) ^ k := by simp [Fintype.card_option]

/-- The `(n + 1) ^ k × (n + 1) ^ k` Kronecker-sum matrix $N_1(x) \boxplus \cdots \boxplus N_k(x)$
indexed by `Fin k → Option (Fin n)`. -/
def kEllipsoidKroneckerSum {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k → Option (Fin n)) (Fin k → Option (Fin n)) ℝ :=
  Matrix.of fun α β ↦ ∑ j : Fin k, focalPencilBlock (u j) x (α j) (β j) *
    ∏ l ∈ Finset.univ.erase j, (if α l = β l then (1 : ℝ) else 0)

lemma kEllipsoidKroneckerSum_def {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    kEllipsoidKroneckerSum u x = Matrix.of fun α β ↦
      ∑ j : Fin k, focalPencilBlock (u j) x (α j) (β j) *
        ∏ l ∈ Finset.univ.erase j, (if α l = β l then (1 : ℝ) else 0) := by rfl

@[simp, grind =] lemma kEllipsoidKroneckerSum_apply {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (α β : Fin k → Option (Fin n)) :
    kEllipsoidKroneckerSum u x α β = ∑ j : Fin k, focalPencilBlock (u j) x (α j) (β j) *
      ∏ l ∈ Finset.univ.erase j, (if α l = β l then (1 : ℝ) else 0) := by rfl

/-- The `(n + 1) ^ k × (n + 1) ^ k` Nie–Parrilo–Sturmfels linear matrix inequality matrix
$\mathcal{M}(x) = r I_{(n+1)^k} - (N_1(x) \boxplus \cdots \boxplus N_k(x))$. -/
def kEllipsoidLmiMatrix {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k → Option (Fin n)) (Fin k → Option (Fin n)) ℝ :=
  r • 1 - kEllipsoidKroneckerSum u x

lemma kEllipsoidLmiMatrix_def {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    kEllipsoidLmiMatrix u r x = r • 1 - kEllipsoidKroneckerSum u x := by rfl

@[simp, grind =] lemma kEllipsoidLmiMatrix_apply {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (α β : Fin k → Option (Fin n)) :
    kEllipsoidLmiMatrix u r x α β =
      (if α = β then r else 0) - kEllipsoidKroneckerSum u x α β := by
  simp [kEllipsoidLmiMatrix_def, Matrix.one_apply]

/-- Constant matrix $H_0 = \mathcal{M}(0)$ of the affine linear matrix pencil representing
`kEllipsoidLmiMatrix u r`. -/
def kEllipsoidLmiH₀ {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Matrix (Fin k → Option (Fin n)) (Fin k → Option (Fin n)) ℝ :=
  kEllipsoidLmiMatrix u r 0

lemma kEllipsoidLmiH₀_def {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    kEllipsoidLmiH₀ u r = kEllipsoidLmiMatrix u r 0 := by rfl

@[simp, grind =] lemma kEllipsoidLmiH₀_apply {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) (α β : Fin k → Option (Fin n)) :
    kEllipsoidLmiH₀ u r α β =
      (if α = β then r else 0) - kEllipsoidKroneckerSum u 0 α β := by
  simp [kEllipsoidLmiH₀_def]

/-- Coordinate coefficient matrices $H_m$ (`m : Fin n`) of the affine linear matrix pencil
representing `kEllipsoidLmiMatrix u r`. -/
def kEllipsoidLmiH (k : ℕ) {n : ℕ} (m : Fin n) :
    Matrix (Fin k → Option (Fin n)) (Fin k → Option (Fin n)) ℝ :=
  kEllipsoidKroneckerSum (fun _ : Fin k ↦ WithLp.toLp 2 (Pi.single m (1 : ℝ))) 0

lemma kEllipsoidLmiH_def (k : ℕ) {n : ℕ} (m : Fin n) :
    kEllipsoidLmiH k m =
      kEllipsoidKroneckerSum (fun _ : Fin k ↦ WithLp.toLp 2 (Pi.single m (1 : ℝ))) 0 := by rfl

@[simp, grind =] lemma kEllipsoidLmiH_apply (k : ℕ) {n : ℕ} (m : Fin n)
    (α β : Fin k → Option (Fin n)) :
    kEllipsoidLmiH k m α β =
      kEllipsoidKroneckerSum (fun _ : Fin k ↦ WithLp.toLp 2 (Pi.single m (1 : ℝ))) 0 α β := by
  rfl

/-- `kEllipsoidLmiMatrix u r x` is the affine linear matrix pencil evaluation
`Matrix.lmiEval (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k) x.ofLp`. -/
theorem kEllipsoidLmiMatrix_eq_lmiEval {k n : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin n))
    (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kEllipsoidLmiMatrix u r x =
      Matrix.lmiEval (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k) x.ofLp := by
  ext α β
  have hb : ∀ j : Fin k, focalPencilBlock (u j) x (α j) (β j) = focalPencilBlock (u j) 0 (α j) (β j)
      - ∑ m : Fin n, x.ofLp m *
        focalPencilBlock (WithLp.toLp 2 (Pi.single m (1 : ℝ))) 0 (α j) (β j) := fun j ↦ by
    cases α j <;> cases β j <;> simp
  simp only [Matrix.lmiEval_apply, kEllipsoidLmiH₀_apply, kEllipsoidLmiH_apply,
    kEllipsoidLmiMatrix_apply, kEllipsoidKroneckerSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hd : ∑ j : Fin k, focalPencilBlock (u j) x (α j) (β j) *
        (∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0) =
      (∑ j : Fin k, focalPencilBlock (u j) 0 (α j) (β j) *
        (∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0)) -
      ∑ j : Fin k, ∑ m : Fin n, x.ofLp m *
        (focalPencilBlock (WithLp.toLp 2 (Pi.single m (1 : ℝ))) 0 (α j) (β j) *
          ∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb j, sub_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hd]; ring

/-- The positive-semidefinite locus of `kEllipsoidLmiMatrix u r` equals the `WithLp.ofLp` preimage
of `Matrix.spectrahedron (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k)`. -/
theorem setOf_posSemidef_kEllipsoidLmiMatrix_eq_preimage_spectrahedron {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    {x : EuclideanSpace ℝ (Fin n) | (kEllipsoidLmiMatrix u r x).PosSemidef} =
      WithLp.ofLp ⁻¹' Matrix.spectrahedron (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k) := by
  ext x; rw [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.mem_spectrahedron_iff,
    kEllipsoidLmiMatrix_eq_lmiEval]

private def splitCoordEquiv {k n : ℕ} (j : Fin k) :
    (Option (Fin n) × {γ : Fin k → Option (Fin n) // γ j = none}) ≃
      (Fin k → Option (Fin n)) where
  toFun p := Function.update p.2.1 j p.1
  invFun α := (α j, ⟨Function.update α j none, Function.update_self j none α⟩)
  left_inv := fun ⟨p, γ, hγ⟩ ↦ by
    ext1; · exact Function.update_self j p γ
    · ext l; by_cases hl : l = j <;> simp [hl, hγ]
  right_inv α := by ext l; by_cases hl : l = j <;> simp [hl]

private lemma kronecker_term_quad {k n : ℕ} (j : Fin k)
    (B : Option (Fin n) → Option (Fin n) → ℝ) (w : (Fin k → Option (Fin n)) → ℝ) :
    (∑ α : Fin k → Option (Fin n), w α * ∑ β : Fin k → Option (Fin n),
        B (α j) (β j) * (∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0) * w β) =
      ∑ γ : {γ : Fin k → Option (Fin n) // γ j = none}, ∑ p : Option (Fin n),
        ∑ q : Option (Fin n),
          w (Function.update γ.1 j p) * B p q * w (Function.update γ.1 j q) := by
  have hinner : ∀ (γ : {γ : Fin k → Option (Fin n) // γ j = none}) (p : Option (Fin n)),
      (∑ β : Fin k → Option (Fin n), B p (β j) *
        (∏ l ∈ Finset.univ.erase j, if Function.update γ.1 j p l = β l then (1 : ℝ) else 0) * w β) =
        ∑ q : Option (Fin n), B p q * w (Function.update γ.1 j q) := fun γ p ↦ by
    rw [← (splitCoordEquiv j).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hprod : ∀ γ' : {γ : Fin k → Option (Fin n) // γ j = none},
        (∏ l ∈ Finset.univ.erase j,
          if Function.update γ.1 j p l = Function.update γ'.1 j q l then (1 : ℝ) else 0) =
          if γ = γ' then 1 else 0 := fun γ' ↦ by
      by_cases hγ : γ = γ'
      · subst hγ; simp only [↓reduceIte]
        exact Finset.prod_eq_one fun l hl ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      · simp only [hγ, ↓reduceIte]
        have hex : ∃ l ∈ Finset.univ.erase j, γ.1 l ≠ γ'.1 l := by
          by_contra hall; push Not at hall; apply hγ; apply Subtype.ext; funext l
          by_cases hl : l = j
          · rw [hl, γ.2, γ'.2]
          · exact hall l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
        obtain ⟨l, hl, hne⟩ := hex
        exact Finset.prod_eq_zero hl
          (by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl), hne])
    have hsum_γ : (∑ γ' : {γ : Fin k → Option (Fin n) // γ j = none},
          B p (Function.update γ'.1 j q j) * (∏ l ∈ Finset.univ.erase j,
            if Function.update γ.1 j p l = Function.update γ'.1 j q l then (1 : ℝ) else 0) *
            w (Function.update γ'.1 j q)) =
        ∑ γ' : {γ : Fin k → Option (Fin n) // γ j = none},
          if γ = γ' then B p q * w (Function.update γ'.1 j q) else 0 :=
      Finset.sum_congr rfl fun γ' _ ↦ by rw [Function.update_self, hprod γ']; split_ifs <;> ring
    change (∑ γ' : {γ : Fin k → Option (Fin n) // γ j = none}, B p (Function.update γ'.1 j q j) *
      (∏ l ∈ Finset.univ.erase j,
        if Function.update γ.1 j p l = Function.update γ'.1 j q l then (1 : ℝ) else 0) *
      w (Function.update γ'.1 j q)) = _
    rw [hsum_γ, Finset.sum_ite_eq]; simp
  rw [← (splitCoordEquiv j).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  change w (Function.update γ.1 j p) * (∑ β, B (Function.update γ.1 j p j) (β j) *
    (∏ l ∈ Finset.univ.erase j, if Function.update γ.1 j p l = β l then (1 : ℝ) else 0) * w β) = _
  rw [Function.update_self, hinner γ p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma focalPencilBlock_quad {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n))
    (z : Option (Fin n) → ℝ) :
    (∑ p : Option (Fin n), ∑ q : Option (Fin n), z p * focalPencilBlock u₀ x p q * z q) =
      2 * z none * ∑ i : Fin n, (u₀ - x).ofLp i * z (some i) := by
  simp only [Fintype.sum_option, focalPencilBlock_none_none, focalPencilBlock_none_some,
    focalPencilBlock_some_none, focalPencilBlock_some_some, mul_zero, zero_mul, add_zero,
    zero_add, Finset.sum_const_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma focalPencilBlock_quad_le {n : ℕ} (u₀ x : EuclideanSpace ℝ (Fin n))
    (z : Option (Fin n) → ℝ) :
    (∑ p : Option (Fin n), ∑ q : Option (Fin n), z p * focalPencilBlock u₀ x p q * z q) ≤
      ‖x - u₀‖ * ∑ p : Option (Fin n), z p ^ 2 := by
  rw [norm_sub_rev x u₀, focalPencilBlock_quad, Fintype.sum_option]
  let s : ℝ := ‖u₀ - x‖
  rcases eq_or_lt_of_le (norm_nonneg (u₀ - x)) with hs0 | hspos
  · simp [norm_eq_zero.mp hs0.symm]
  · have hs_sq : ∑ i : Fin n, (u₀ - x).ofLp i ^ 2 = s ^ 2 := by
      dsimp [s]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hsos : 0 ≤ ∑ i : Fin n, (s * z (some i) - z none * (u₀ - x).ofLp i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin n, (s * z (some i) - z none * (u₀ - x).ofLp i) ^ 2 =
        s * (s * (z none ^ 2 + ∑ i : Fin n, z (some i) ^ 2) -
          2 * z none * ∑ i : Fin n, (u₀ - x).ofLp i * z (some i)) := by
      have h1 : ∑ i : Fin n, (s * z (some i) - z none * (u₀ - x).ofLp i) ^ 2 =
          s ^ 2 * (∑ i : Fin n, z (some i) ^ 2) -
            2 * s * z none * (∑ i : Fin n, (u₀ - x).ofLp i * z (some i)) +
            z none ^ 2 * ∑ i : Fin n, (u₀ - x).ofLp i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hs_sq]; ring
    rw [hexp] at hsos; linarith [nonneg_of_mul_nonneg_right hsos hspos]

/-- **Nie–Parrilo–Sturmfels spectrahedral characterization of $k$-ellipsoids**: a point
`x : EuclideanSpace ℝ (Fin n)` belongs to `kEllipsoid u r` if and only if
`kEllipsoidLmiMatrix u r x` is positive semidefinite. -/
theorem mem_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ kEllipsoid u r ↔ (kEllipsoidLmiMatrix u r x).PosSemidef := by
  have hsymm : (kEllipsoidLmiMatrix u r x).IsHermitian := by
    ext α β
    simp only [Matrix.conjTranspose_apply, star_trivial, kEllipsoidLmiMatrix_apply,
      kEllipsoidKroneckerSum_apply]
    rw [show (if β = α then r else 0) = if α = β then r else 0 by simp [eq_comm]]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show focalPencilBlock (u j) x (β j) (α j) = focalPencilBlock (u j) x (α j) (β j) by
      cases α j <;> cases β j <;> simp]
    congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp [eq_comm]
  have hquad_eq : ∀ w : (Fin k → Option (Fin n)) → ℝ,
      star w ⬝ᵥ (kEllipsoidLmiMatrix u r x).mulVec w = r * (∑ α, w α ^ 2) -
        ∑ j : Fin k, ∑ γ : {γ : Fin k → Option (Fin n) // γ j = none}, ∑ p : Option (Fin n),
          ∑ q : Option (Fin n), w (Function.update γ.1 j p) * focalPencilBlock (u j) x p q *
            w (Function.update γ.1 j q) := fun w ↦ by
    have hmul : ∀ α, ((kEllipsoidLmiMatrix u r x).mulVec w) α = r * w α - ∑ j : Fin k, ∑ β,
        focalPencilBlock (u j) x (α j) (β j) *
          (∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0) * w β := fun α ↦ by
      simp only [Matrix.mulVec, dotProduct, kEllipsoidLmiMatrix_apply, sub_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        kEllipsoidKroneckerSum_apply, Finset.sum_mul]
      congr 1; exact Finset.sum_comm
    calc star w ⬝ᵥ (kEllipsoidLmiMatrix u r x).mulVec w
      _ = (∑ α, w α * (r * w α)) - ∑ α, ∑ j : Fin k, w α * ∑ β,
            focalPencilBlock (u j) x (α j) (β j) *
              (∏ l ∈ Finset.univ.erase j, if α l = β l then (1 : ℝ) else 0) * w β := by
          simp only [star_trivial, dotProduct, hmul, mul_sub, Finset.sum_sub_distrib,
            Finset.mul_sum]
      _ = r * (∑ α, w α ^ 2) - ∑ j : Fin k, ∑ γ : {γ : Fin k → Option (Fin n) // γ j = none},
            ∑ p : Option (Fin n), ∑ q : Option (Fin n),
              w (Function.update γ.1 j p) * focalPencilBlock (u j) x p q *
                w (Function.update γ.1 j q) := by
          have h1 : (∑ α : Fin k → Option (Fin n), w α * (r * w α)) = r * ∑ α, w α ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1, Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦
            kronecker_term_quad j (fun p q ↦ focalPencilBlock (u j) x p q) w
  have hnorm_split : ∀ (j : Fin k) (w : (Fin k → Option (Fin n)) → ℝ),
      ∑ γ : {γ : Fin k → Option (Fin n) // γ j = none}, ∑ p : Option (Fin n),
        w (Function.update γ.1 j p) ^ 2 = ∑ α : Fin k → Option (Fin n), w α ^ 2 := fun j w ↦ by
    rw [← (splitCoordEquiv j).sum_comp, Fintype.sum_prod_type_right]; rfl
  rw [mem_kEllipsoid_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hle ↦ ⟨hsymm, fun w ↦ ?_⟩, fun ⟨_, hq⟩ ↦ ?_⟩
  · rw [hquad_eq]
    have hbound : (∑ j : Fin k, ∑ γ : {γ : Fin k → Option (Fin n) // γ j = none},
          ∑ p : Option (Fin n), ∑ q : Option (Fin n),
            w (Function.update γ.1 j p) * focalPencilBlock (u j) x p q *
              w (Function.update γ.1 j q)) ≤
        (∑ j : Fin k, ‖x - u j‖) * ∑ α : Fin k → Option (Fin n), w α ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (Finset.sum_le_sum fun γ _ ↦ focalPencilBlock_quad_le (u j) x _).trans_eq ?_
      rw [← Finset.mul_sum, hnorm_split j w]
    have hw_nn : 0 ≤ ∑ α : Fin k → Option (Fin n), w α ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hle hw_nn]
  · let z : Fin k → Option (Fin n) → ℝ := fun j p ↦
      if ‖u j - x‖ = 0 then Option.elim p 1 (fun _ ↦ 0)
      else Option.elim p ‖u j - x‖ (fun i ↦ (u j - x).ofLp i)
    let w : (Fin k → Option (Fin n)) → ℝ := fun α ↦ ∏ m : Fin k, z m (α m)
    have hz_eq : ∀ j : Fin k, (∑ p : Option (Fin n), ∑ q : Option (Fin n),
          z j p * focalPencilBlock (u j) x p q * z j q) =
        ‖x - u j‖ * ∑ p : Option (Fin n), z j p ^ 2 := fun j ↦ by
      rw [norm_sub_rev x (u j), focalPencilBlock_quad, Fintype.sum_option]
      by_cases hs : ‖u j - x‖ = 0
      · simp [z, norm_eq_zero.mp hs]
      · have hsq : ∑ i : Fin n, (u j - x).ofLp i ^ 2 = ‖u j - x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
        simp only [z, hs, ↓reduceIte, Option.elim_none, Option.elim_some, ← sq, hsq]; ring
    have hw_pos : 0 < ∑ α : Fin k → Option (Fin n), w α ^ 2 := by
      have h0 : 0 < w (fun _ ↦ none) := Finset.prod_pos fun j _ ↦ by
        dsimp [z]; split_ifs with hs
        · exact zero_lt_one
        · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs)
      exact lt_of_lt_of_le (sq_pos_of_pos h0)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
    have hw_term : ∀ j : Fin k, (∑ γ : {γ : Fin k → Option (Fin n) // γ j = none},
          ∑ p : Option (Fin n), ∑ q : Option (Fin n), w (Function.update γ.1 j p) *
            focalPencilBlock (u j) x p q * w (Function.update γ.1 j q)) =
        ‖x - u j‖ * ∑ α : Fin k → Option (Fin n), w α ^ 2 := fun j ↦ by
      have hfac : ∀ (γ : {γ : Fin k → Option (Fin n) // γ j = none}) (p : Option (Fin n)),
          w (Function.update γ.1 j p) = (∏ m ∈ Finset.univ.erase j, z m (γ.1 m)) * z j p :=
        fun γ p ↦ by
          dsimp [w]
          rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ z m (Function.update γ.1 j p m))
            (Finset.mem_univ j), Function.update_self, mul_comm]
          exact congrArg (· * z j p) (Finset.prod_congr rfl fun m hm ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])
      rw [← hnorm_split j w, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hl : (∑ p : Option (Fin n), ∑ q : Option (Fin n), w (Function.update γ.1 j p) *
            focalPencilBlock (u j) x p q * w (Function.update γ.1 j q)) =
          (∏ m ∈ Finset.univ.erase j, z m (γ.1 m)) ^ 2 * ∑ p : Option (Fin n), ∑ q : Option (Fin n),
            z j p * focalPencilBlock (u j) x p q * z j q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hfac γ p, hfac γ q]; ring
      rw [hl, hz_eq j, ← mul_assoc, mul_comm _ ‖x - u j‖, mul_assoc, Finset.mul_sum]
      exact congrArg (‖x - u j‖ * ·) (Finset.sum_congr rfl fun p _ ↦ by rw [hfac γ p]; ring)
    have hw_nn := hq w; rw [hquad_eq] at hw_nn; simp_rw [hw_term, ← Finset.sum_mul] at hw_nn
    have hprod_nn : 0 ≤ (r - ∑ j : Fin k, ‖x - u j‖) * ∑ α : Fin k → Option (Fin n), w α ^ 2 := by
      linarith
    linarith [nonneg_of_mul_nonneg_left hprod_nn hw_pos]

/-- Every $k$-ellipsoid `kEllipsoid u r` is the `WithLp.ofLp` preimage of the spectrahedron
`Matrix.spectrahedron (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k)`. -/
theorem kEllipsoid_eq_preimage_spectrahedron {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    kEllipsoid u r =
      WithLp.ofLp ⁻¹' Matrix.spectrahedron (kEllipsoidLmiH₀ u r) (kEllipsoidLmiH k) := by
  rw [← setOf_posSemidef_kEllipsoidLmiMatrix_eq_preimage_spectrahedron]
  ext x; exact mem_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix u r x

/-- Equivalence between maximizing an objective `f` over `kEllipsoid u r` and maximizing `f`
subject to the semidefinite constraint `(kEllipsoidLmiMatrix u r x).PosSemidef`. -/
theorem isMaxOn_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix {k n : ℕ}
    (u : Fin k → EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    (x ∈ kEllipsoid u r ∧ IsMaxOn f (kEllipsoid u r) x) ↔
      ((kEllipsoidLmiMatrix u r x).PosSemidef ∧
        IsMaxOn f {y | (kEllipsoidLmiMatrix u r y).PosSemidef} x) := by
  have hset : kEllipsoid u r = {y | (kEllipsoidLmiMatrix u r y).PosSemidef} := by
    ext y; exact mem_kEllipsoid_iff_posSemidef_kEllipsoidLmiMatrix u r y
  rw [hset, Set.mem_ofPred_eq]

end KEllipsoid

end Papers.arxiv_2403_02095
