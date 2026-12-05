module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bryan E. Cain,
"Characteristics of Distance Matrices, A Second Look",
arXiv:2411.12082 (v1, 2024-11-18), https://arxiv.org/abs/2411.12082.
Original paper copyright (c) 2024 Bryan E. Cain, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Foundational Definitions for Distance Matrices, Robustness, Concordance, and Correlation

This module formalizes the foundational carriers, norm axioms, row-vector functionals, distance
matrices, column operations, nearest-neighbor sets, robustness measures, concordance, and distance
matrix correlation from Bryan E. Cain, *Characteristics of Distance Matrices, A Second Look*
(`arXiv:2411.12082v1`).

## Main declarations

* `Papers.«arxiv-2411.12082».RowFunctional`, `Papers.«arxiv-2411.12082».rowMatrixEquiv`: real-valued
  functionals across finite row vectors of arbitrary length and the linear equivalence between
  `1 × k` real matrices and `Fin k → ℝ`.
* `Papers.«arxiv-2411.12082».IsRowNorm`, `Papers.«arxiv-2411.12082».IsZeroDropInvariant`,
  `Papers.«arxiv-2411.12082».IsUnitNormalized`: row-norm axioms (positivity, absolute homogeneity,
  and subadditivity), invariance under removing zero entries, and normalization on `[1]`.
* `Papers.«arxiv-2411.12082».nonzeroEntries`, `Papers.«arxiv-2411.12082».dropZeros`: ordered
  extraction of nonzero entries of a finite real vector.
* `Papers.«arxiv-2411.12082».lpRowNorm`, `Papers.«arxiv-2411.12082».sqEuclideanCoeff`: the $\ell_p$
  row norms $N_p$ for $p \in [1, \infty]$ and the squared Euclidean functional $L$.
* `Papers.«arxiv-2411.12082».distanceMatrix`: the $n \times n$ pairwise row-distance matrix
  $D(F, X)$ with $(i, j)$-entry $F(X_j - X_i)$, together with column-addition,
  constant-column-appending, and column-removal operations (`constColMatrix`, `appendCols`,
  `appendZeroCols`, `appendSingleCol`, `removeCol`).
* `Papers.«arxiv-2411.12082».nearSet`, `Papers.«arxiv-2411.12082».nearCount`: off-diagonal
  nearest-neighbor index sets $\mathrm{NEAR}(F, X, i)$ and total nearest-neighbor count
  $\mathrm{NEAR}(F, X)$.
* `Papers.«arxiv-2411.12082».IsOneColExt`, `Papers.«arxiv-2411.12082».robPlus`,
  `Papers.«arxiv-2411.12082».robMinusRowChanges`, `Papers.«arxiv-2411.12082».robMinus`: one-column
  extensions and the robustness measures $\mathrm{ROB}^+(F, X, X')$ and $\mathrm{ROB}^-(F, X)$.
* `Papers.«arxiv-2411.12082».cord`: concordance $\mathrm{CORD}(F_1, F_2, X)$ between
  nearest-neighbor sets of two row functionals.
* `Papers.«arxiv-2411.12082».distMatrixExp`, `Papers.«arxiv-2411.12082».distMatrixUpperExp`,
  `Papers.«arxiv-2411.12082».distMatrixCov`, `Papers.«arxiv-2411.12082».distMatrixVar`,
  `Papers.«arxiv-2411.12082».IsCorrDefined`, `Papers.«arxiv-2411.12082».distMatrixCorr`: uniform
  and upper-triangular expectations, Hadamard covariance and variance, non-degeneracy predicate,
  and Pearson correlation coefficient $\rho(F_1, F_2, X)$ of two distance matrices.

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`):
* Introduction — row vectors $M(1)$, norm axioms (i)–(iii), zero-removal property (iv), unit
  normalization (v), distance matrices $D(N, X)$, and constant-column invariance:
  `RowFunctional`, `rowMatrixEquiv`, `IsRowNorm`, `nonzeroEntries`, `dropZeros`,
  `IsZeroDropInvariant`, `IsUnitNormalized`, `distanceMatrix`, `IsConstantCol`, `constColMatrix`,
  `appendCols`, `appendZeroCols`, `appendSingleCol`, `removeCol`,
  `distanceMatrix_add_constColMatrix`, `distanceMatrix_appendCols_constColMatrix`.
* Introduction — $p$-norms $N_p$ ($p \in [1, \infty]$): `lpRowNorm`, `isRowNorm_lpRowNorm`,
  `isZeroDropInvariant_lpRowNorm`, `isUnitNormalized_lpRowNorm`.
* Nearest Neighbors: `nearSet`, `nearCount`.
* Robustness: `IsOneColExt`, `robPlus`, `robMinusRowChanges`, `robMinus`.
* Concordance: `cord`.
* The Correlation Coefficient of Two Distance Matrices (including the squared Euclidean functional
  $L$): `sqEuclideanCoeff`, `distMatrixExp`, `distMatrixUpperExp`, `distMatrixCov`,
  `distMatrixVar`, `IsCorrDefined`, `distMatrixCorr`.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2411_12082

/-! ### Row functionals and `1 × k` row matrices -/

/-- A real-valued functional defined uniformly on finite real row vectors `Fin k → ℝ` of every
length `k : ℕ`, modeling functions on $M(1) = \bigcup_{k \ge 0} M(1 \times k)$. -/
abbrev RowFunctional : Type := ∀ ⦃k : ℕ⦄, (Fin k → ℝ) → ℝ

/-- The canonical `ℝ`-linear equivalence identifying `1 × k` real matrices
`Matrix (Fin 1) (Fin k) ℝ` with length-`k` real vectors `Fin k → ℝ`. -/
def rowMatrixEquiv (k : ℕ) : Matrix (Fin 1) (Fin k) ℝ ≃ₗ[ℝ] (Fin k → ℝ) where
  toFun M := M 0
  invFun v := Matrix.of fun _ ↦ v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv M := by
    ext i j
    fin_cases i
    rfl
  right_inv _ := rfl

/-- Evaluating `rowMatrixEquiv k` extracts row `0` of the `1 × k` matrix. -/
@[simp, grind =]
theorem rowMatrixEquiv_apply (k : ℕ) (M : Matrix (Fin 1) (Fin k) ℝ) :
    rowMatrixEquiv k M = M 0 := by
  rfl

/-- Evaluating `(rowMatrixEquiv k).symm v` at any row index `i : Fin 1` recovers `v`. -/
@[simp, grind =]
theorem rowMatrixEquiv_symm_apply (k : ℕ) (v : Fin k → ℝ) (i : Fin 1) :
    (rowMatrixEquiv k).symm v i = v := by
  rfl

/-! ### Row-norm axioms, zero-entry removal, and unit normalization -/

/-- Predicate that a `RowFunctional` `N` is a norm on finite real row vectors of every length:
it vanishes on zero vectors, is strictly positive on nonzero vectors, is absolutely homogeneous
under real scalar multiplication, and satisfies the triangle inequality on vectors of equal
length. -/
class IsRowNorm (N : RowFunctional) : Prop where
  /-- A row norm vanishes on the zero vector of every length `k`. -/
  apply_zero (k : ℕ) : N (0 : Fin k → ℝ) = 0
  /-- A row norm is strictly positive on every nonzero vector. -/
  pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} : v ≠ 0 → 0 < N v
  /-- Absolute homogeneity $N(c v) = |c| N(v)$ under scalar multiplication by $c \in \mathbb{R}$. -/
  map_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) : N (c • v) = |c| * N v
  /-- Subadditivity (triangle inequality) $N(v + w) \le N(v) + N(w)$ for vectors of the same
  length. -/
  add_le {k : ℕ} (v w : Fin k → ℝ) : N (v + w) ≤ N v + N w

/-- A row norm maps the zero vector `0 : Fin k → ℝ` to `0`. -/
theorem apply_zero' (N : RowFunctional) [IsRowNorm N] {k : ℕ} :
    N (0 : Fin k → ℝ) = 0 :=
  IsRowNorm.apply_zero k

/-- For a row norm `N`, `N v = 0` holds if and only if `v = 0`. -/
theorem apply_eq_zero_iff (N : RowFunctional) [IsRowNorm N] {k : ℕ} {v : Fin k → ℝ} :
    N v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hv
    exact (IsRowNorm.pos_of_ne_zero (N := N) hv).ne' h
  · rintro rfl
    exact apply_zero' N

/-- For a row norm `N`, `0 < N v` holds if and only if `v ≠ 0`. -/
theorem apply_pos_iff (N : RowFunctional) [IsRowNorm N] {k : ℕ} {v : Fin k → ℝ} :
    0 < N v ↔ v ≠ 0 := by
  refine ⟨?_, IsRowNorm.pos_of_ne_zero⟩
  rintro h rfl
  exact lt_irrefl 0 (apply_zero' N (k := k) ▸ h)

/-- Every row norm takes nonnegative values on all finite real vectors. -/
theorem apply_nonneg (N : RowFunctional) [IsRowNorm N] {k : ℕ} (v : Fin k → ℝ) :
    0 ≤ N v := by
  by_cases hv : v = 0
  · subst hv
    exact (apply_zero' N).ge
  · exact (IsRowNorm.pos_of_ne_zero hv).le

/-- Every row norm is invariant under negation: `N (-v) = N v`. -/
theorem apply_neg (N : RowFunctional) [IsRowNorm N] {k : ℕ} (v : Fin k → ℝ) :
    N (-v) = N v := by
  have hneg : -v = (-1 : ℝ) • v := by simp
  rw [hneg, IsRowNorm.map_smul (N := N), abs_neg, abs_one, one_mul]

/-- Every row norm is symmetric in differences: `N (v - w) = N (w - v)`. -/
theorem apply_sub_comm (N : RowFunctional) [IsRowNorm N] {k : ℕ} (v w : Fin k → ℝ) :
    N (v - w) = N (w - v) := by
  rw [← neg_sub w v, apply_neg N]

/-- Reverse triangle inequality `|N v - N w| ≤ N (v - w)` for a row norm `N`. -/
theorem abs_sub_apply_le (N : RowFunctional) [IsRowNorm N] {k : ℕ} (v w : Fin k → ℝ) :
    |N v - N w| ≤ N (v - w) := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := IsRowNorm.add_le (N := N) (v - w) w
    rw [sub_add_cancel] at h1
    linarith
  · have h2 := IsRowNorm.add_le (N := N) (w - v) v
    rw [sub_add_cancel, apply_sub_comm N w v] at h2
    linarith

/-- The list of nonzero entries of `v : Fin k → ℝ` in coordinate order. -/
noncomputable def nonzeroEntries {k : ℕ} (v : Fin k → ℝ) : List ℝ :=
  (List.ofFn v).filter (· ≠ 0)

/-- The vector obtained from `v : Fin k → ℝ` by removing all zero entries while preserving order. -/
noncomputable def dropZeros {k : ℕ} (v : Fin k → ℝ) : Fin (nonzeroEntries v).length → ℝ :=
  (nonzeroEntries v).get

/-- Unfolding lemma for `nonzeroEntries`. -/
theorem nonzeroEntries_def {k : ℕ} (v : Fin k → ℝ) :
    nonzeroEntries v = (List.ofFn v).filter (· ≠ 0) := by
  rfl

/-- Unfolding lemma for `dropZeros`. -/
theorem dropZeros_def {k : ℕ} (v : Fin k → ℝ) :
    dropZeros v = (nonzeroEntries v).get := by
  rfl

/-- The zero vector of any length has empty `nonzeroEntries`. -/
@[simp, grind =]
theorem nonzeroEntries_zero {k : ℕ} : nonzeroEntries (0 : Fin k → ℝ) = [] := by
  simp [nonzeroEntries_def]

/-- The list `nonzeroEntries v` is empty if and only if `v = 0`. -/
theorem nonzeroEntries_eq_nil_iff {k : ℕ} {v : Fin k → ℝ} :
    nonzeroEntries v = [] ↔ v = 0 := by
  rw [nonzeroEntries_def, List.filter_eq_nil_iff]
  simp [funext_iff]

/-- Invariance of a row functional `F` under removing all zero entries of any nonzero vector `v`. -/
class IsZeroDropInvariant (F : RowFunctional) : Prop where
  /-- Removing all zero entries from a nonzero vector `v` preserves the value `F v`. -/
  apply_eq_dropZeros {k : ℕ} (v : Fin k → ℝ) (hv : v ≠ 0) : F v = F (dropZeros v)

/-- If `F` is zero-drop invariant and vanishes on zero vectors of every length, then `F` assigns
equal values to any two vectors (possibly of different lengths) with identical `nonzeroEntries`. -/
theorem apply_eq_of_nonzeroEntries_eq (F : RowFunctional) [IsZeroDropInvariant F]
    (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {k j : ℕ} {u : Fin k → ℝ} {v : Fin j → ℝ}
    (h : nonzeroEntries u = nonzeroEntries v) : F u = F v := by
  by_cases hu : u = 0
  · have hv : v = 0 :=
      nonzeroEntries_eq_nil_iff.mp (h.symm.trans (nonzeroEntries_eq_nil_iff.mpr hu))
    subst hu hv
    rw [h0, h0]
  · have hne : nonzeroEntries v ≠ [] := by
      rw [← h]
      exact mt nonzeroEntries_eq_nil_iff.mp hu
    have hv : v ≠ 0 := mt nonzeroEntries_eq_nil_iff.mpr hne
    rw [IsZeroDropInvariant.apply_eq_dropZeros (F := F) u hu,
      IsZeroDropInvariant.apply_eq_dropZeros (F := F) v hv, dropZeros_def, dropZeros_def]
    exact congrArg (fun L : List ℝ ↦ F L.get) h

/-- A zero-drop-invariant row norm assigns equal values to any two vectors with identical
`nonzeroEntries`. -/
theorem IsRowNorm.apply_eq_of_nonzeroEntries_eq (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {k j : ℕ} {u : Fin k → ℝ} {v : Fin j → ℝ}
    (h : nonzeroEntries u = nonzeroEntries v) : N u = N v :=
  Papers.arxiv_2411_12082.apply_eq_of_nonzeroEntries_eq N IsRowNorm.apply_zero h

/-- Unit normalization of a row functional on the single-entry unit vector `[1]`. -/
class IsUnitNormalized (F : RowFunctional) : Prop where
  /-- Evaluating `F` on the single-entry vector `fun _ : Fin 1 ↦ 1` yields `1`. -/
  apply_singleton_one : F (fun _ : Fin 1 ↦ (1 : ℝ)) = 1

/-- A unit-normalized row functional evaluates to `1` on `fun _ : Fin 1 ↦ 1`. -/
theorem apply_singleton_one' (F : RowFunctional) [IsUnitNormalized F] :
    F (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 :=
  IsUnitNormalized.apply_singleton_one

/-- Every unit-normalized row norm evaluates on a `1`-vector `v : Fin 1 → ℝ` to `|v 0|`. -/
theorem apply_fin_one (N : RowFunctional) [IsRowNorm N] [IsUnitNormalized N] (v : Fin 1 → ℝ) :
    N v = |v 0| := by
  have hv : v = v 0 • (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i
    simp
  calc
    N v = N (v 0 • (fun _ : Fin 1 ↦ (1 : ℝ))) := congrArg (fun w : Fin 1 → ℝ ↦ N w) hv
    _ = |v 0| * N (fun _ : Fin 1 ↦ (1 : ℝ)) := IsRowNorm.map_smul (v 0) _
    _ = |v 0| := by rw [apply_singleton_one' N, mul_one]

/-! ### $\ell_p$ row norms $N_p$ and the squared Euclidean functional $L$ -/

/-- The $\ell_p$ row functional $N_p$ ($p \in [0, \infty]$), defined via the norm on `PiLp p`.
For $p \in [1, \infty]$, this is the standard $p$-norm on finite real row vectors. -/
noncomputable def lpRowNorm (p : ℝ≥0∞) : RowFunctional :=
  fun ⦃k⦄ v ↦ ‖(WithLp.toLp p v : PiLp p (fun _ : Fin k ↦ ℝ))‖

/-- Unfolding lemma for `lpRowNorm`. -/
theorem lpRowNorm_def (p : ℝ≥0∞) {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm p v = ‖(WithLp.toLp p v : PiLp p (fun _ : Fin k ↦ ℝ))‖ := by
  rfl

/-- For $p = \infty$, `lpRowNorm ⊤ v` is the supremum $\sup_i |v_i|$. -/
theorem lpRowNorm_top_apply {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm ⊤ v = ⨆ i : Fin k, |v i| := by
  simp [lpRowNorm_def, PiLp.norm_eq_ciSup, Real.norm_eq_abs]

/-- For $p = \infty$ and $k > 0$, `lpRowNorm ⊤ v` equals the maximum of
`{|v i| : i ∈ Finset.univ}`. -/
theorem lpRowNorm_top_eq_max' {k : ℕ} (hk : 0 < k) (v : Fin k → ℝ) :
    lpRowNorm ⊤ v =
      (Finset.univ.image (fun i : Fin k ↦ |v i|)).max'
        ((Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)).image _) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  rw [lpRowNorm_top_apply]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦
      Finset.le_max' _ |v i| (Finset.mem_image_of_mem (fun j : Fin k ↦ |v j|) (Finset.mem_univ i))
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact le_ciSup (Finite.bddAbove_range fun j : Fin k ↦ |v j|) i

/-- For $0 < p.\mathrm{toReal}$ (in particular $1 \le p < \infty$), `lpRowNorm p v` is
$(\sum_i |v_i|^p)^{1/p}$. -/
theorem lpRowNorm_of_ne_top_apply {p : ℝ≥0∞} (hp : 0 < p.toReal) {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm p v = (∑ i : Fin k, |v i| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [lpRowNorm_def, PiLp.norm_eq_sum hp, Real.norm_eq_abs]

/-- For real $r \ge 1$, `lpRowNorm (ENNReal.ofReal r) v` equals $(\sum_i |v_i|^r)^{1/r}$. -/
theorem lpRowNorm_ofReal_apply {r : ℝ} (hr : 1 ≤ r) {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm (ENNReal.ofReal r) v = (∑ i : Fin k, |v i| ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < (ENNReal.ofReal r).toReal := by
    simpa [ENNReal.toReal_ofReal hr0.le] using hr0
  rw [lpRowNorm_of_ne_top_apply hp, ENNReal.toReal_ofReal hr0.le]

/-- For $p = 1$, `lpRowNorm 1 v` is the Manhattan norm $\sum_i |v_i|$. -/
theorem lpRowNorm_one_apply {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm 1 v = ∑ i : Fin k, |v i| := by
  simp [lpRowNorm_def, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

/-- For $p = 2$, `lpRowNorm 2 v` is the Euclidean norm $\sqrt{\sum_i v_i^2}$. -/
theorem lpRowNorm_two_apply {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm 2 v = Real.sqrt (∑ i : Fin k, (v i) ^ 2) := by
  simp [lpRowNorm_def, PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]

private lemma sum_filter_ne_zero_map (L : List ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ((L.filter (· ≠ 0)).map f).sum = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    by_cases ha : a = 0
    · rw [List.filter_cons_of_neg (by simpa using ha), List.map_cons, List.sum_cons, ha, hf0,
        zero_add, ih]
    · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]

private lemma sum_dropZeros_eq {k : ℕ} (v : Fin k → ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin (nonzeroEntries v).length, f (dropZeros v i) = ∑ i : Fin k, f (v i) := by
  rw [← List.sum_ofFn, ← List.sum_ofFn (f := fun i ↦ f (v i))]
  change (List.ofFn (f ∘ dropZeros v)).sum = (List.ofFn (f ∘ v)).sum
  rw [← List.map_ofFn, ← List.map_ofFn, dropZeros_def, List.ofFn_get, nonzeroEntries_def,
    sum_filter_ne_zero_map _ f hf0]

/-- Explicit constructor showing `lpRowNorm p` satisfies the row-norm axioms whenever `1 ≤ p`. -/
theorem isRowNorm_lpRowNorm {p : ℝ≥0∞} (hp : 1 ≤ p) : IsRowNorm (lpRowNorm p) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨fun k ↦ ?_, fun {k v} hv ↦ ?_, fun {k} c v ↦ ?_, fun {k} v w ↦ ?_⟩
  · simp [lpRowNorm_def]
  · rw [lpRowNorm_def, norm_pos_iff]
    exact mt (WithLp.toLp_eq_zero p).mp hv
  · simp [lpRowNorm_def, norm_smul]
  · simpa only [lpRowNorm_def, WithLp.toLp_add] using
      norm_add_le (WithLp.toLp p v) (WithLp.toLp p w)

/-- For `[Fact (1 ≤ p)]`, `lpRowNorm p` is a row norm. -/
instance instIsRowNormLpRowNorm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] : IsRowNorm (lpRowNorm p) :=
  isRowNorm_lpRowNorm hp.out

/-- Explicit constructor showing `lpRowNorm p` is invariant under dropping zero entries when
`1 ≤ p`. -/
theorem isZeroDropInvariant_lpRowNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsZeroDropInvariant (lpRowNorm p) where
  apply_eq_dropZeros {k} v hv := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [lpRowNorm_top_apply, lpRowNorm_top_apply]
      have hlen : 0 < (nonzeroEntries v).length :=
        List.length_pos_iff.mpr (mt nonzeroEntries_eq_nil_iff.mp hv)
      have : Nonempty (Fin (nonzeroEntries v).length) := Fin.pos_iff_nonempty.mp hlen
      have hk : Nonempty (Fin k) := by
        obtain ⟨i, _⟩ := Function.ne_iff.mp hv
        exact ⟨i⟩
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun i ↦ ?_
        by_cases hvi : v i = 0
        · rw [hvi, abs_zero]
          exact (abs_nonneg (dropZeros v ⟨0, hlen⟩)).trans
            (le_ciSup (Finite.bddAbove_range fun j ↦ |dropZeros v j|) ⟨0, hlen⟩)
        · have hmem : v i ∈ nonzeroEntries v := by
            rw [nonzeroEntries_def, List.mem_filter]
            exact ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true hvi⟩
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
          rw [← hj, ← dropZeros_def]
          exact le_ciSup (Finite.bddAbove_range fun l ↦ |dropZeros v l|) j
      · refine ciSup_le fun j ↦ ?_
        have hmem : dropZeros v j ∈ List.ofFn v := by
          have h1 : dropZeros v j ∈ nonzeroEntries v := by
            rw [dropZeros_def]
            exact List.get_mem _ j
          rw [nonzeroEntries_def, List.mem_filter] at h1
          exact h1.1
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        rw [← hi]
        exact le_ciSup (Finite.bddAbove_range fun l ↦ |v l|) i
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      rw [lpRowNorm_of_ne_top_apply hp0, lpRowNorm_of_ne_top_apply hp0]
      congr 1
      exact (sum_dropZeros_eq v (fun x ↦ |x| ^ p.toReal) (by simp [Real.zero_rpow hp0.ne'])).symm

/-- For `[Fact (1 ≤ p)]`, `lpRowNorm p` is invariant under dropping zero entries. -/
instance instIsZeroDropInvariantLpRowNorm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] :
    IsZeroDropInvariant (lpRowNorm p) :=
  isZeroDropInvariant_lpRowNorm hp.out

/-- Explicit constructor showing `lpRowNorm p` satisfies unit normalization `N_p([1]) = 1` when
`1 ≤ p`. -/
theorem isUnitNormalized_lpRowNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsUnitNormalized (lpRowNorm p) where
  apply_singleton_one := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp [lpRowNorm_top_apply]
    · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      simp [lpRowNorm_of_ne_top_apply hp0]

/-- For `[Fact (1 ≤ p)]`, `lpRowNorm p` is unit normalized. -/
instance instIsUnitNormalizedLpRowNorm {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] :
    IsUnitNormalized (lpRowNorm p) :=
  isUnitNormalized_lpRowNorm hp.out

/-- The squared Euclidean row functional $L(v) = \sum_{i=1}^k v_i^2 = (N_2(v))^2$. -/
def sqEuclideanCoeff : RowFunctional :=
  fun ⦃k⦄ v ↦ ∑ i : Fin k, (v i) ^ 2

/-- Unfolding lemma for `sqEuclideanCoeff`. -/
theorem sqEuclideanCoeff_def {k : ℕ} (v : Fin k → ℝ) :
    sqEuclideanCoeff v = ∑ i : Fin k, (v i) ^ 2 := by
  rfl

/-- Evaluation of `sqEuclideanCoeff` as the sum of squared coordinates. -/
@[simp, grind =]
theorem sqEuclideanCoeff_apply {k : ℕ} (v : Fin k → ℝ) :
    sqEuclideanCoeff v = ∑ i : Fin k, (v i) ^ 2 := by
  rfl

/-- `sqEuclideanCoeff` vanishes on the zero vector of every length. -/
@[simp high, grind =]
theorem sqEuclideanCoeff_zero {k : ℕ} :
    sqEuclideanCoeff (0 : Fin k → ℝ) = 0 := by
  simp

/-- `sqEuclideanCoeff v` equals the square `(lpRowNorm 2 v) ^ 2` of the Euclidean row norm. -/
theorem sqEuclideanCoeff_eq_lpRowNorm_two_sq {k : ℕ} (v : Fin k → ℝ) :
    sqEuclideanCoeff v = (lpRowNorm 2 v) ^ 2 := by
  rw [sqEuclideanCoeff_apply, lpRowNorm_two_apply,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))]

/-- `sqEuclideanCoeff` is invariant under removing zero entries. -/
instance instIsZeroDropInvariantSqEuclideanCoeff : IsZeroDropInvariant sqEuclideanCoeff where
  apply_eq_dropZeros v _ := (sum_dropZeros_eq v (fun x ↦ x ^ 2) (by norm_num)).symm

/-- `sqEuclideanCoeff` satisfies unit normalization `L([1]) = 1`. -/
instance instIsUnitNormalizedSqEuclideanCoeff : IsUnitNormalized sqEuclideanCoeff where
  apply_singleton_one := by simp

/-! ### Pairwise row-distance matrices $D(F, X)$ and column operations -/

/-- The $n \times n$ distance matrix $D(F, X)$ associated by a row functional `F` to an $n \times k$
real data matrix `X`, with $(i, j)$-entry $F(X_j - X_i)$. -/
def distanceMatrix (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ F (X j - X i)

/-- Unfolding lemma for `distanceMatrix`. -/
theorem distanceMatrix_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    distanceMatrix F X = Matrix.of fun i j ↦ F (X j - X i) := by
  rfl

/-- Entrywise evaluation of `distanceMatrix F X` at `(i, j)`. -/
@[simp, grind =]
theorem distanceMatrix_apply (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i j : Fin n) :
    distanceMatrix F X i j = F (X j - X i) := by
  rfl

/-- Every entry of `distanceMatrix N X` is nonnegative when `N` is a row norm. -/
theorem distanceMatrix_nonneg (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    0 ≤ distanceMatrix N X i j := by
  simp only [distanceMatrix_apply]
  exact apply_nonneg N (X j - X i)

/-- Diagonal entries of `distanceMatrix N X` vanish when `N` is a row norm. -/
@[simp high, grind =]
theorem distanceMatrix_diag (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    distanceMatrix N X i i = 0 := by
  rw [distanceMatrix_apply, sub_self, apply_zero' N]

/-- Off-diagonal symmetry `distanceMatrix N X i j = distanceMatrix N X j i` for a row norm `N`. -/
theorem distanceMatrix_comm (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (i j : Fin n) :
    distanceMatrix N X i j = distanceMatrix N X j i := by
  simp only [distanceMatrix_apply]
  exact apply_sub_comm N (X j) (X i)

/-- The distance matrix `distanceMatrix N X` of any data matrix `X` under a row norm `N` is
symmetric. -/
theorem distanceMatrix_isSymm (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) :
    (distanceMatrix N X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ distanceMatrix_comm N X j i

/-- For a row norm `N`, the distance matrix of the zero $n \times k$ matrix is `0`. -/
@[simp, grind =]
theorem distanceMatrix_zero (N : RowFunctional) [IsRowNorm N] {n k : ℕ} :
    distanceMatrix N (0 : Matrix (Fin n) (Fin k) ℝ) = 0 := by
  ext i j
  rw [distanceMatrix_apply, Matrix.zero_apply]
  have hsub : (0 : Matrix (Fin n) (Fin k) ℝ) j - (0 : Matrix (Fin n) (Fin k) ℝ) i = 0 := by
    ext l
    simp
  rw [hsub, apply_zero' N]

/-- Predicate that a column vector `c : Fin n → ℝ` has identical entries in every row. -/
def IsConstantCol {n : ℕ} (c : Fin n → ℝ) : Prop :=
  ∃ a : ℝ, ∀ i, c i = a

/-- Characterization of `IsConstantCol`. -/
@[simp, grind =]
theorem isConstantCol_iff {n : ℕ} {c : Fin n → ℝ} :
    IsConstantCol c ↔ ∃ a : ℝ, ∀ i, c i = a := by
  rfl

/-- The $n \times k$ matrix whose `l`-th column is identically equal to `c l` in every row. -/
def constColMatrix {n k : ℕ} (c : Fin k → ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun _ l ↦ c l

/-- Unfolding lemma for `constColMatrix`. -/
theorem constColMatrix_def {n k : ℕ} (c : Fin k → ℝ) :
    constColMatrix (n := n) c = Matrix.of fun _ l ↦ c l := by
  rfl

/-- Entrywise evaluation of `constColMatrix c`. -/
@[simp, grind =]
theorem constColMatrix_apply {n k : ℕ} (c : Fin k → ℝ) (i : Fin n) (l : Fin k) :
    constColMatrix c i l = c l := by
  rfl

/-- Horizontal concatenation adjoining the $n \times m$ matrix `Z` to the right of the $n \times k$
matrix `X`. -/
def appendCols {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin (k + m)) ℝ :=
  Matrix.of fun i l ↦ Fin.addCases (X i) (Z i) l

/-- Unfolding lemma for `appendCols`. -/
theorem appendCols_def {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Z : Matrix (Fin n) (Fin m) ℝ) :
    appendCols X Z = Matrix.of fun i l ↦ Fin.addCases (X i) (Z i) l := by
  rfl

/-- Evaluating `appendCols X Z` on a left column index `Fin.castAdd m l` returns `X i l`. -/
@[simp, grind =]
theorem appendCols_castAdd {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (l : Fin k) :
    appendCols X Z i (Fin.castAdd m l) = X i l := by
  simp [appendCols_def]

/-- Evaluating `appendCols X Z` on a right column index `Fin.natAdd k r` returns `Z i r`. -/
@[simp, grind =]
theorem appendCols_natAdd {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (r : Fin m) :
    appendCols X Z i (Fin.natAdd k r) = Z i r := by
  simp [appendCols_def]

/-- Adjoining `m` zero columns to the right of `X : Matrix (Fin n) (Fin k) ℝ`. -/
def appendZeroCols {n k : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin (k + m)) ℝ :=
  appendCols X 0

/-- Unfolding lemma for `appendZeroCols`. -/
theorem appendZeroCols_def {n k : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) :
    appendZeroCols m X = appendCols X 0 := by
  rfl

/-- Evaluating `appendZeroCols m X` on an original column index `Fin.castAdd m l` returns
`X i l`. -/
@[simp, grind =]
theorem appendZeroCols_castAdd {n k : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n)
    (l : Fin k) :
    appendZeroCols m X i (Fin.castAdd m l) = X i l := by
  simp [appendZeroCols_def]

/-- Evaluating `appendZeroCols m X` on an adjoined column index `Fin.natAdd k r` returns `0`. -/
@[simp, grind =]
theorem appendZeroCols_natAdd {n k : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n)
    (r : Fin m) :
    appendZeroCols m X i (Fin.natAdd k r) = 0 := by
  simp [appendZeroCols_def]

/-- Adjoining a single final column `y : Fin n → ℝ` to `X : Matrix (Fin n) (Fin k) ℝ`. -/
def appendSingleCol {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (X i) (y i)

/-- Unfolding lemma for `appendSingleCol`. -/
theorem appendSingleCol_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    appendSingleCol X y = Matrix.of fun i ↦ Fin.snoc (X i) (y i) := by
  rfl

/-- Evaluating `appendSingleCol X y` at `l.castSucc` recovers `X i l`. -/
@[simp, grind =]
theorem appendSingleCol_castSucc {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ)
    (i : Fin n) (l : Fin k) :
    appendSingleCol X y i l.castSucc = X i l := by
  simp [appendSingleCol_def]

/-- Evaluating `appendSingleCol X y` at `Fin.last k` returns `y i`. -/
@[simp, grind =]
theorem appendSingleCol_last {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (i : Fin n) :
    appendSingleCol X y i (Fin.last k) = y i := by
  simp [appendSingleCol_def]

/-- Removing the `j`-th column from `X : Matrix (Fin n) (Fin k) ℝ`, producing an
$n \times (k - 1)$ matrix. -/
def removeCol {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    Matrix (Fin n) (Fin (k - 1)) ℝ :=
  Matrix.of fun i l ↦ X i (if l.val < j.val then ⟨l.val, by omega⟩ else ⟨l.val + 1, by omega⟩)

/-- Unfolding lemma for `removeCol`. -/
theorem removeCol_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    removeCol X j =
      Matrix.of fun i l ↦
        X i (if l.val < j.val then ⟨l.val, by omega⟩ else ⟨l.val + 1, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `removeCol X j`. -/
@[simp, grind =]
theorem removeCol_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) (i : Fin n)
    (l : Fin (k - 1)) :
    removeCol X j i l =
      X i (if l.val < j.val then ⟨l.val, by omega⟩ else ⟨l.val + 1, by omega⟩) := by
  rfl

/-- Adding a constant-column matrix `constColMatrix c` to `X` leaves `distanceMatrix F` unchanged
for every row functional `F`. -/
@[simp, grind =]
theorem distanceMatrix_add_constColMatrix (F : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (c : Fin k → ℝ) :
    distanceMatrix F (X + constColMatrix c) = distanceMatrix F X := by
  ext i j
  simp only [distanceMatrix_apply]
  congr 1
  ext l
  simp

private lemma ofFn_addCases {k m : ℕ} (u : Fin k → ℝ) (w : Fin m → ℝ) :
    List.ofFn (Fin.addCases u w) = List.ofFn u ++ List.ofFn w := by
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  have hidx : idx < k + m := by simpa using h1
  simp only [List.getElem_ofFn]
  by_cases hlt : idx < k
  · have hcast : (⟨idx, hidx⟩ : Fin (k + m)) = Fin.castAdd m ⟨idx, hlt⟩ := by
      ext
      rfl
    rw [hcast, Fin.addCases_left, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
  · have hnat : (⟨idx, hidx⟩ : Fin (k + m)) = Fin.natAdd k ⟨idx - k, by omega⟩ := by
      ext
      simp
      omega
    rw [hnat, Fin.addCases_right, List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt),
      List.getElem_ofFn]
    simp

/-- Adjoining constant columns `constColMatrix d` to `X` preserves `nonzeroEntries` of every
pairwise row difference. -/
@[simp, grind =]
theorem nonzeroEntries_appendCols_constColMatrix {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (d : Fin m → ℝ) (i j : Fin n) :
    nonzeroEntries (appendCols X (constColMatrix d) j - appendCols X (constColMatrix d) i) =
      nonzeroEntries (X j - X i) := by
  have hdiff :
      appendCols X (constColMatrix d) j - appendCols X (constColMatrix d) i =
        Fin.addCases (X j - X i) (0 : Fin m → ℝ) := by
    ext l
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) l <;> simp
  rw [hdiff, nonzeroEntries_def, ofFn_addCases, List.filter_append]
  have hzero : (List.ofFn (0 : Fin m → ℝ)).filter (· ≠ 0) = [] :=
    nonzeroEntries_zero
  rw [hzero, List.append_nil, ← nonzeroEntries_def]

/-- Adjoining constant columns `constColMatrix d` to `X` preserves `distanceMatrix F` for any
zero-drop-invariant functional `F` vanishing on zero vectors. -/
theorem distanceMatrix_appendCols_constColMatrix (F : RowFunctional) [IsZeroDropInvariant F]
    (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (d : Fin m → ℝ) :
    distanceMatrix F (appendCols X (constColMatrix d)) = distanceMatrix F X := by
  ext i j
  simp only [distanceMatrix_apply]
  exact apply_eq_of_nonzeroEntries_eq F h0 (nonzeroEntries_appendCols_constColMatrix X d i j)

/-- Adjoining constant columns `constColMatrix d` to `X` preserves `distanceMatrix N` for any
zero-drop-invariant row norm `N`. -/
@[simp, grind =]
theorem IsRowNorm.distanceMatrix_appendCols_constColMatrix (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (d : Fin m → ℝ) :
    distanceMatrix N (appendCols X (constColMatrix d)) = distanceMatrix N X :=
  Papers.arxiv_2411_12082.distanceMatrix_appendCols_constColMatrix N IsRowNorm.apply_zero X d

/-- Adjoining `m` zero columns to `X` preserves `distanceMatrix N` for any zero-drop-invariant row
norm `N`. -/
@[simp, grind =]
theorem IsRowNorm.distanceMatrix_appendZeroCols (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {n k : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin k) ℝ) :
    distanceMatrix N (appendZeroCols m X) = distanceMatrix N X := by
  have h0 : (0 : Matrix (Fin n) (Fin m) ℝ) = constColMatrix 0 := by
    ext i r
    simp
  rw [appendZeroCols_def, h0, IsRowNorm.distanceMatrix_appendCols_constColMatrix]

/-- Adjoining constant columns `constColMatrix d` to `X` preserves `distanceMatrix` under the
squared Euclidean functional `sqEuclideanCoeff`. -/
@[simp, grind =]
theorem sqEuclideanCoeff_distanceMatrix_appendCols_constColMatrix {n k m : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (d : Fin m → ℝ) :
    distanceMatrix sqEuclideanCoeff (appendCols X (constColMatrix d)) =
      distanceMatrix sqEuclideanCoeff X :=
  distanceMatrix_appendCols_constColMatrix sqEuclideanCoeff (fun _ ↦ sqEuclideanCoeff_zero) X d

/-- Adjoining a single constant column `fun _ ↦ c` to `X` preserves `distanceMatrix F` for any
zero-drop-invariant functional `F` vanishing on zero vectors. -/
theorem distanceMatrix_appendSingleCol_const (F : RowFunctional) [IsZeroDropInvariant F]
    (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (c : ℝ) :
    distanceMatrix F (appendSingleCol X (fun _ ↦ c)) = distanceMatrix F X := by
  have heq : appendSingleCol X (fun _ ↦ c) = appendCols X (constColMatrix (fun _ : Fin 1 ↦ c)) := by
    ext i l
    refine Fin.lastCases ?_ (fun r ↦ ?_) l
    · change appendSingleCol X (fun _ ↦ c) i (Fin.last k) =
        appendCols X (constColMatrix (fun _ : Fin 1 ↦ c)) i (Fin.natAdd k 0)
      simp
    · change appendSingleCol X (fun _ ↦ c) i r.castSucc =
        appendCols X (constColMatrix (fun _ : Fin 1 ↦ c)) i (Fin.castAdd 1 r)
      simp
  rw [heq, distanceMatrix_appendCols_constColMatrix F h0]

/-- Adjoining a single constant column `fun _ ↦ c` to `X` preserves `distanceMatrix N` for any
zero-drop-invariant row norm `N`. -/
@[simp]
theorem IsRowNorm.distanceMatrix_appendSingleCol_const (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (c : ℝ) :
    distanceMatrix N (appendSingleCol X (fun _ ↦ c)) = distanceMatrix N X :=
  Papers.arxiv_2411_12082.distanceMatrix_appendSingleCol_const N IsRowNorm.apply_zero X c

/-! ### Nearest neighbors, robustness, concordance, and correlation -/

/-- The set $\mathrm{NEAR}(F, X, i)$ of off-diagonal row indices $j \neq i$ achieving the minimum
off-diagonal entry in row $i$ of `distanceMatrix F X`. -/
noncomputable def nearSet (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦
    j ≠ i ∧ ∀ m : Fin n, m ≠ i → distanceMatrix F X i j ≤ distanceMatrix F X i m

/-- Unfolding lemma for `nearSet`. -/
theorem nearSet_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i : Fin n) :
    nearSet F X i =
      Finset.univ.filter fun j ↦
        j ≠ i ∧ ∀ m : Fin n, m ≠ i → distanceMatrix F X i j ≤ distanceMatrix F X i m := by
  rfl

/-- Membership characterization for `nearSet F X i`. -/
@[simp, grind =]
theorem mem_nearSet_iff {F : RowFunctional} {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {i j : Fin n} :
    j ∈ nearSet F X i ↔
      j ≠ i ∧ ∀ m : Fin n, m ≠ i → distanceMatrix F X i j ≤ distanceMatrix F X i m := by
  simp [nearSet_def]

/-- No row index `i` belongs to its own nearest-neighbor set `nearSet F X i`. -/
theorem notMem_nearSet_self (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) :
    i ∉ nearSet F X i := by
  simp

/-- Nearest-neighbor sets depend on `(F, X)` only through `distanceMatrix F X`. -/
theorem nearSet_congr_distanceMatrix {F₁ F₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin n) (Fin k₂) ℝ}
    (h : distanceMatrix F₁ X = distanceMatrix F₂ Y) (i : Fin n) :
    nearSet F₁ X i = nearSet F₂ Y i := by
  ext j
  simp only [mem_nearSet_iff, h]

/-- Total nearest-neighbor count $\mathrm{NEAR}(F, X) = \sum_{i=1}^n \#\mathrm{NEAR}(F, X, i)$. -/
noncomputable def nearCount (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : ℕ :=
  ∑ i : Fin n, (nearSet F X i).card

/-- Unfolding lemma for `nearCount`. -/
theorem nearCount_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    nearCount F X = ∑ i : Fin n, (nearSet F X i).card := by
  rfl

/-- Total nearest-neighbor count depends on `(F, X)` only through `distanceMatrix F X`. -/
theorem nearCount_congr_distanceMatrix {F₁ F₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin n) (Fin k₂) ℝ}
    (h : distanceMatrix F₁ X = distanceMatrix F₂ Y) :
    nearCount F₁ X = nearCount F₂ Y := by
  simp only [nearCount_def, nearSet_congr_distanceMatrix h]

/-- Predicate that `X' : Matrix (Fin n) (Fin (k + 1)) ℝ` agrees with `X : Matrix (Fin n) (Fin k) ℝ`
on its first `k` columns. -/
def IsOneColExt {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) : Prop :=
  ∀ (i : Fin n) (l : Fin k), X' i l.castSucc = X i l

/-- Characterization of `IsOneColExt`. -/
@[simp, grind =]
theorem isOneColExt_iff {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {X' : Matrix (Fin n) (Fin (k + 1)) ℝ} :
    IsOneColExt X X' ↔ ∀ (i : Fin n) (l : Fin k), X' i l.castSucc = X i l := by
  rfl

/-- `appendSingleCol X y` is a one-column extension of `X`. -/
@[simp high, grind =]
theorem isOneColExt_appendSingleCol {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) :
    IsOneColExt X (appendSingleCol X y) := by
  simp

/-- Every one-column extension `X'` of `X` equals `appendSingleCol X` applied to the last column of
`X'`. -/
theorem eq_appendSingleCol_of_isOneColExt {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ}
    {X' : Matrix (Fin n) (Fin (k + 1)) ℝ} (h : IsOneColExt X X') :
    X' = appendSingleCol X (fun i ↦ X' i (Fin.last k)) := by
  ext i l
  refine Fin.lastCases ?_ (fun r ↦ ?_) l
  · simp
  · simp [h i r]

/-- Column-addition robustness
$\mathrm{ROB}^+(F, X, X') =
\frac{\sum_i \#(\mathrm{NEAR}(F, X, i) \cap \mathrm{NEAR}(F, X', i))}{\mathrm{NEAR}(F, X)}$. -/
noncomputable def robPlus (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) : ℝ :=
  ((∑ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card : ℕ) : ℝ) / (nearCount F X : ℝ)

/-- Unfolding lemma for `robPlus`. -/
theorem robPlus_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (X' : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    robPlus F X X' =
      ((∑ i : Fin n, (nearSet F X i ∩ nearSet F X' i).card : ℕ) : ℝ) / (nearCount F X : ℝ) := by
  rfl

/-- `robPlus F X X'` depends on `(F, X, X')` only through the two distance matrices
`distanceMatrix F X` and `distanceMatrix F X'`. -/
theorem robPlus_congr_distanceMatrix {F₁ F₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X₁ : Matrix (Fin n) (Fin k₁) ℝ} {X₁' : Matrix (Fin n) (Fin (k₁ + 1)) ℝ}
    {X₂ : Matrix (Fin n) (Fin k₂) ℝ} {X₂' : Matrix (Fin n) (Fin (k₂ + 1)) ℝ}
    (h : distanceMatrix F₁ X₁ = distanceMatrix F₂ X₂)
    (h' : distanceMatrix F₁ X₁' = distanceMatrix F₂ X₂') :
    robPlus F₁ X₁ X₁' = robPlus F₂ X₂ X₂' := by
  simp only [robPlus_def, nearSet_congr_distanceMatrix h, nearSet_congr_distanceMatrix h',
    nearCount_congr_distanceMatrix h]

/-- Number $n_j$ of rows $i \in \{1, \dots, n\}$ whose nearest-neighbor set changes upon removing
column `j` from `X`. -/
noncomputable def robMinusRowChanges (F : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ nearSet F X i ≠ nearSet F (removeCol X j) i).card

/-- Unfolding lemma for `robMinusRowChanges`. -/
theorem robMinusRowChanges_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (j : Fin k) :
    robMinusRowChanges F X j =
      (Finset.univ.filter fun i : Fin n ↦ nearSet F X i ≠ nearSet F (removeCol X j) i).card := by
  rfl

/-- Column-removal robustness $\mathrm{ROB}^-(F, X) = 1 - \frac{\sum_{j=1}^k n_j}{n k}$. -/
noncomputable def robMinus (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  1 - ((∑ j : Fin k, robMinusRowChanges F X j : ℕ) : ℝ) / ((n * k : ℕ) : ℝ)

/-- Unfolding lemma for `robMinus`. -/
theorem robMinus_def (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    robMinus F X = 1 - ((∑ j : Fin k, robMinusRowChanges F X j : ℕ) : ℝ) / ((n * k : ℕ) : ℝ) := by
  rfl

/-- Concordance
$\mathrm{CORD}(F_1, F_2, X) =
\frac{\#\{i : \mathrm{NEAR}(F_1, X, i) = \mathrm{NEAR}(F_2, X, i)\}}{n}$
of two row functionals on `X`. -/
noncomputable def cord (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i).card : ℝ) / (n : ℝ)

/-- Unfolding lemma for `cord`. -/
theorem cord_def (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    cord F₁ F₂ X =
      ((Finset.univ.filter fun i : Fin n ↦ nearSet F₁ X i = nearSet F₂ X i).card : ℝ) /
        (n : ℝ) := by
  rfl

/-- Concordance `cord F₁ F₂ X` depends on `(F₁, F₂, X)` only through the two distance matrices
`distanceMatrix F₁ X` and `distanceMatrix F₂ X`. -/
theorem cord_congr_distanceMatrix {F₁ F₂ G₁ G₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin n) (Fin k₂) ℝ}
    (h₁ : distanceMatrix F₁ X = distanceMatrix G₁ Y)
    (h₂ : distanceMatrix F₂ X = distanceMatrix G₂ Y) :
    cord F₁ F₂ X = cord G₁ G₂ Y := by
  simp only [cord_def, nearSet_congr_distanceMatrix h₁, nearSet_congr_distanceMatrix h₂]

/-- Uniform expectation $\mathbb{E}(A) = \frac{1}{n^2} \sum_{i, j} A_{ij}$ of an $n \times n$ real
matrix over $\Omega = \{1, \dots, n\} \times \{1, \dots, n\}$. -/
noncomputable def distMatrixExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, A i j) / ((n : ℝ) ^ 2)

/-- Unfolding lemma for `distMatrixExp`. -/
theorem distMatrixExp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixExp A = (∑ i : Fin n, ∑ j : Fin n, A i j) / ((n : ℝ) ^ 2) := by
  rfl

/-- Strict upper-triangular expectation $\frac{2}{n(n - 1)} \sum_{i < j} A_{ij}$ of an $n \times n$
real matrix over $T = \{(i, j) : i < j\}$. -/
noncomputable def distMatrixUpperExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), A p.1 p.2) /
    ((n : ℝ) * ((n : ℝ) - 1))

/-- Unfolding lemma for `distMatrixUpperExp`. -/
theorem distMatrixUpperExp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixUpperExp A =
      2 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), A p.1 p.2) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
  rfl

/-- Covariance $\mathrm{cov}(A, B) = \mathbb{E}((A - \mathbb{E}(A)) \odot (B - \mathbb{E}(B)))$ of
two $n \times n$ real matrices with respect to the uniform measure on `Fin n × Fin n`. -/
noncomputable def distMatrixCov {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  distMatrixExp
    ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙ (B - Matrix.of fun _ _ ↦ distMatrixExp B))

/-- Unfolding lemma for `distMatrixCov`. -/
theorem distMatrixCov_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixCov A B =
      distMatrixExp
        ((A - Matrix.of fun _ _ ↦ distMatrixExp A) ⊙
          (B - Matrix.of fun _ _ ↦ distMatrixExp B)) := by
  rfl

/-- Variance $\mathrm{var}(A) = \mathrm{cov}(A, A)$ of an $n \times n$ real matrix with respect to
the uniform measure on `Fin n × Fin n`. -/
noncomputable def distMatrixVar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  distMatrixCov A A

/-- Unfolding lemma for `distMatrixVar`. -/
theorem distMatrixVar_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    distMatrixVar A = distMatrixCov A A := by
  rfl

/-- Predicate that the correlation coefficient $\rho(F_1, F_2, X)$ is well-defined, i.e., both
distance matrices `distanceMatrix F₁ X` and `distanceMatrix F₂ X` have positive variance. -/
def IsCorrDefined (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  0 < distMatrixVar (distanceMatrix F₁ X) ∧ 0 < distMatrixVar (distanceMatrix F₂ X)

/-- Characterization of `IsCorrDefined`. -/
@[simp, grind =]
theorem isCorrDefined_iff {F₁ F₂ : RowFunctional} {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} :
    IsCorrDefined F₁ F₂ X ↔
      0 < distMatrixVar (distanceMatrix F₁ X) ∧ 0 < distMatrixVar (distanceMatrix F₂ X) := by
  rfl

/-- Pearson correlation coefficient
$\rho(F_1, F_2, X) =
\frac{\mathrm{cov}(D(F_1, X), D(F_2, X))}{\sqrt{\mathrm{var}(D(F_1, X))\,\mathrm{var}(D(F_2, X))}}$
of two distance matrices. -/
noncomputable def distMatrixCorr (F₁ F₂ : RowFunctional) {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  distMatrixCov (distanceMatrix F₁ X) (distanceMatrix F₂ X) /
    Real.sqrt (distMatrixVar (distanceMatrix F₁ X) * distMatrixVar (distanceMatrix F₂ X))

/-- Unfolding lemma for `distMatrixCorr`. -/
theorem distMatrixCorr_def (F₁ F₂ : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    distMatrixCorr F₁ F₂ X =
      distMatrixCov (distanceMatrix F₁ X) (distanceMatrix F₂ X) /
        Real.sqrt (distMatrixVar (distanceMatrix F₁ X) * distMatrixVar (distanceMatrix F₂ X)) := by
  rfl

/-- `distMatrixCorr F₁ F₂ X` depends on `(F₁, F₂, X)` only through `distanceMatrix F₁ X` and
`distanceMatrix F₂ X`. -/
theorem distMatrixCorr_congr_distanceMatrix {F₁ F₂ G₁ G₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin n) (Fin k₂) ℝ}
    (h₁ : distanceMatrix F₁ X = distanceMatrix G₁ Y)
    (h₂ : distanceMatrix F₂ X = distanceMatrix G₂ Y) :
    distMatrixCorr F₁ F₂ X = distMatrixCorr G₁ G₂ Y := by
  simp only [distMatrixCorr_def, h₁, h₂]

/-- `IsCorrDefined F₁ F₂ X` depends on `(F₁, F₂, X)` only through `distanceMatrix F₁ X` and
`distanceMatrix F₂ X`. -/
theorem isCorrDefined_congr_distanceMatrix {F₁ F₂ G₁ G₂ : RowFunctional} {n k₁ k₂ : ℕ}
    {X : Matrix (Fin n) (Fin k₁) ℝ} {Y : Matrix (Fin n) (Fin k₂) ℝ}
    (h₁ : distanceMatrix F₁ X = distanceMatrix G₁ Y)
    (h₂ : distanceMatrix F₂ X = distanceMatrix G₂ Y) :
    IsCorrDefined F₁ F₂ X ↔ IsCorrDefined G₁ G₂ Y := by
  simp only [isCorrDefined_iff, h₁, h₂]

end Papers.arxiv_2411_12082
