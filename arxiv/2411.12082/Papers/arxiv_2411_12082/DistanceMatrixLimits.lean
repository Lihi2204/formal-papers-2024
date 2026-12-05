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

public import Papers.arxiv_2411_12082.Defs
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Symmetries, $p$-Norm Monotonicity, and Column-Asymptotic Limits of Distance Matrices

This module formalizes the geometric symmetries, $p$-norm monotonicity, and column-asymptotic
limit theorems from the Introduction of Bryan E. Cain, *Characteristics of Distance Matrices, A
Second Look* (`arXiv:2411.12082v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.12082».openRowBall`, `Papers.«arxiv-2411.12082».openMatrixBall`: open
  $k$-dimensional $N$-balls in `Fin k → ℝ` and open $n \times k$ matrix $N$-balls via
  `finProdFinEquiv`, together with openness and nonemptiness results (`isOpen_openRowBall`,
  `isOpen_openMatrixBall`).
* `Papers.«arxiv-2411.12082».distanceMatrix_add_and_appendCols_constColMatrix`: combined invariance
  of `distanceMatrix N` under adding constant columns and adjoining constant columns.
* `Papers.«arxiv-2411.12082».RowNormedVec`,
  `Papers.«arxiv-2411.12082».distanceMatrix_of_isometryEquiv_map_zero`,
  `Papers.«arxiv-2411.12082».distanceMatrix_of_linear_isometry`: Mazur–Ulam linearity and
  distance-matrix invariance under origin-fixing $N$-isometries and linear norm-preserving maps.
* `Papers.«arxiv-2411.12082».removeRow`, `Papers.«arxiv-2411.12082».removeRowCol`,
  `Papers.«arxiv-2411.12082».distanceMatrix_removeRow`,
  `Papers.«arxiv-2411.12082».distanceMatrix_permMatrix_mul`: row removal and row permutation
  equivariance $D(F, PX) = P D(F, X) P^T$.
* `Papers.«arxiv-2411.12082».lpRowNorm_anti`: monotonicity $N_p(v) \le N_q(v)$ for
  $1 \le q \le p \le \infty$.
* `Papers.«arxiv-2411.12082».MatrixWithCols`, `Papers.«arxiv-2411.12082».EqualColTuple`,
  `Papers.«arxiv-2411.12082».evalDistFunc`, `Papers.«arxiv-2411.12082».evalDistFuncEqualCol`,
  `Papers.«arxiv-2411.12082».hasColumnLimit_iff_const`,
  `Papers.«arxiv-2411.12082».isStrictIncSeqLimit_iff_mem_closure_range`: the two column-asymptotic
  limit theorems for functions of distance matrices.

## Source correspondence

Corresponds to `arXiv:2411.12082v1` (`main.tex`, Introduction):
* Open $k$-dimensional and $n \times k$ $N$-balls: `openRowBall`, `openMatrixBall`,
  `isOpen_openRowBall`, `isOpen_openMatrixBall`.
* Combined constant-column addition and appending invariance:
  `distanceMatrix_add_and_appendCols_constColMatrix`.
* Origin-fixing $N$-isometries and Mazur–Ulam theorem: `RowNormedVec`,
  `distanceMatrix_of_isometryEquiv_map_zero`,
  `distanceMatrix_of_isometryEquiv_map_zero_of_preserve`, `distanceMatrix_of_linear_isometry`.
* Row removal and row permutation equivariance: `removeRow`, `removeRowCol`,
  `distanceMatrix_removeRow`, `distanceMatrix_permMatrix_mul`.
* Column-asymptotic limit theorems (Theorem 1 and Theorem 2 of the Introduction):
  `MatrixWithCols`, `EqualColTuple`, `evalDistFunc`, `evalDistFuncEqualCol`,
  `hasColumnLimit_iff_const`, `hasEqualColLimit_iff_const`,
  `isStrictIncSeqLimit_iff_mem_closure_range`.
* Monotonicity of $p$-norms $N_p \le N_q$ for $1 \le q \le p \le \infty$: `lpRowNorm_anti`.
-/

public section

open Filter Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2411_12082

/-! ### Open $N$-balls in row-vector and matrix spaces -/

/-- The open $k$-dimensional $N$-ball $\{w \in \mathbb{R}^k : N(w - z) < r\}$ of radius `r`
centered at `z : Fin k → ℝ`. -/
def openRowBall (N : RowFunctional) {k : ℕ} (z : Fin k → ℝ) (r : ℝ) : Set (Fin k → ℝ) :=
  {w | N (w - z) < r}

/-- Unfolding lemma for `openRowBall`. -/
theorem openRowBall_def (N : RowFunctional) {k : ℕ} (z : Fin k → ℝ) (r : ℝ) :
    openRowBall N z r = {w | N (w - z) < r} := by
  rfl

/-- Membership characterization for `openRowBall N z r`. -/
@[simp, grind =]
theorem mem_openRowBall_iff {N : RowFunctional} {k : ℕ} {z w : Fin k → ℝ} {r : ℝ} :
    w ∈ openRowBall N z r ↔ N (w - z) < r := by
  rfl

/-- Every center `z` lies in `openRowBall N z r` whenever `0 < r` and `N` is a row norm. -/
theorem self_mem_openRowBall (N : RowFunctional) [IsRowNorm N] {k : ℕ} (z : Fin k → ℝ) {r : ℝ}
    (hr : 0 < r) :
    z ∈ openRowBall N z r := by
  rw [mem_openRowBall_iff, sub_self, apply_zero' N]
  exact hr

/-- Flattening an $n \times k$ real matrix to a length-$(n \cdot k)$ row vector via
`finProdFinEquiv`. -/
def flattenMatrix {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Fin (n * k) → ℝ :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    X p.1 p.2

/-- Unfolding lemma for `flattenMatrix`. -/
theorem flattenMatrix_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    flattenMatrix X = fun idx ↦
      let p := finProdFinEquiv.symm idx
      X p.1 p.2 := by
  rfl

/-- Entrywise evaluation of `flattenMatrix`. -/
@[simp, grind =]
theorem flattenMatrix_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (idx : Fin (n * k)) :
    flattenMatrix X idx = X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- `flattenMatrix` is linear with respect to matrix subtraction. -/
theorem flattenMatrix_sub {n k : ℕ} (X Z : Matrix (Fin n) (Fin k) ℝ) :
    flattenMatrix (X - Z) = flattenMatrix X - flattenMatrix Z := by
  ext idx
  simp

/-- The open $n \times k$ matrix $N$-ball $\{X \in M(n \times k) : N(\mathrm{vec}(X - Z)) < r\}$
centered at `Z : Matrix (Fin n) (Fin k) ℝ` using `finProdFinEquiv`. -/
def openMatrixBall (N : RowFunctional) {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    Set (Matrix (Fin n) (Fin k) ℝ) :=
  {X | flattenMatrix X ∈ openRowBall N (flattenMatrix Z) r}

/-- Unfolding lemma for `openMatrixBall`. -/
theorem openMatrixBall_def (N : RowFunctional) {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    openMatrixBall N Z r = {X | flattenMatrix X ∈ openRowBall N (flattenMatrix Z) r} := by
  rfl

/-- Membership characterization for `openMatrixBall N Z r`. -/
@[simp, grind =]
theorem mem_openMatrixBall_iff {N : RowFunctional} {n k : ℕ} {Z X : Matrix (Fin n) (Fin k) ℝ}
    {r : ℝ} :
    X ∈ openMatrixBall N Z r ↔ N (flattenMatrix (X - Z)) < r := by
  rw [openMatrixBall_def, Set.mem_ofPred_eq, mem_openRowBall_iff, flattenMatrix_sub]

/-- Every center `Z` lies in `openMatrixBall N Z r` whenever `0 < r` and `N` is a row norm. -/
theorem self_mem_openMatrixBall (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) {r : ℝ} (hr : 0 < r) :
    Z ∈ openMatrixBall N Z r := by
  rw [mem_openMatrixBall_iff, sub_self]
  have hzero : flattenMatrix (0 : Matrix (Fin n) (Fin k) ℝ) = 0 := by
    ext idx
    simp
  rw [hzero, apply_zero' N]
  exact hr

private lemma rowNorm_le_sum_basis (N : RowFunctional) [IsRowNorm N] {k : ℕ} (u : Fin k → ℝ) :
    N u ≤ ∑ i : Fin k, |u i| * N (Pi.single i 1) := by
  have hu : u = ∑ i : Fin k, u i • Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    N u = N (∑ i : Fin k, u i • Pi.single i 1) := congrArg (fun v : Fin k → ℝ ↦ N v) hu
    _ ≤ ∑ i : Fin k, N (u i • Pi.single i 1) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [apply_zero' N]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (IsRowNorm.add_le (N := N) _ _).trans (add_le_add le_rfl ih)
    _ = ∑ i : Fin k, |u i| * N (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact IsRowNorm.map_smul (N := N) (u i) (Pi.single i 1)

/-- Every row norm `N` is continuous with respect to the product topology on `Fin k → ℝ`. -/
theorem continuous_rowNorm (N : RowFunctional) [IsRowNorm N] (k : ℕ) :
    Continuous (fun v : Fin k → ℝ ↦ N v) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  let C : ℝ := ∑ i : Fin k, N (Pi.single i 1)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ apply_nonneg N _
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun w hw ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |N w - N z| ≤ N (w - z) := abs_sub_apply_le N w z
  have h2 : N (w - z) ≤ C * dist w z := by
    calc
      N (w - z) ≤ ∑ i : Fin k, |w i - z i| * N (Pi.single i 1) := rowNorm_le_sum_basis N (w - z)
      _ ≤ ∑ i : Fin k, dist w z * N (Pi.single i 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcoord : |w i - z i| ≤ dist w z := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist w z i
        exact mul_le_mul_of_nonneg_right hcoord (apply_nonneg N _)
      _ = C * dist w z := by
        rw [← Finset.mul_sum]
        ring
  have h3 : C * dist w z < ε := by
    calc
      C * dist w z ≤ (C + 1) * dist w z := by nlinarith [dist_nonneg (x := w) (y := z)]
      _ < (C + 1) * (ε / (C + 1)) := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  linarith

/-- `flattenMatrix` is continuous on `Matrix (Fin n) (Fin k) ℝ`. -/
theorem continuous_flattenMatrix (n k : ℕ) :
    Continuous (flattenMatrix (n := n) (k := k)) := by
  refine continuous_pi fun idx ↦ ?_
  have h1 : Continuous (fun X : Matrix (Fin n) (Fin k) ℝ ↦ X (finProdFinEquiv.symm idx).1) :=
    continuous_apply _
  exact (continuous_apply _).comp h1

/-- Every open $k$-dimensional $N$-ball `openRowBall N z r` is open in `Fin k → ℝ`. -/
theorem isOpen_openRowBall (N : RowFunctional) [IsRowNorm N] {k : ℕ} (z : Fin k → ℝ) (r : ℝ) :
    IsOpen (openRowBall N z r) := by
  have heq : openRowBall N z r = (fun w : Fin k → ℝ ↦ N (w - z)) ⁻¹' Set.Iio r := rfl
  rw [heq]
  exact isOpen_Iio.preimage ((continuous_rowNorm N k).comp (continuous_id.sub continuous_const))

/-- Every open $n \times k$ matrix $N$-ball `openMatrixBall N Z r` is open in
`Matrix (Fin n) (Fin k) ℝ`. -/
theorem isOpen_openMatrixBall (N : RowFunctional) [IsRowNorm N] {n k : ℕ}
    (Z : Matrix (Fin n) (Fin k) ℝ) (r : ℝ) :
    IsOpen (openMatrixBall N Z r) := by
  rw [openMatrixBall_def]
  exact (isOpen_openRowBall N (flattenMatrix Z) r).preimage (continuous_flattenMatrix n k)

/-! ### Combined constant-column addition and appending invariance -/

/-- Adding constant columns `constColMatrix c` to `X` and simultaneously adjoining constant columns
`constColMatrix d` leaves `distanceMatrix F` unchanged for any zero-drop-invariant functional `F`
vanishing on zero vectors. -/
theorem distanceMatrix_add_and_appendCols_constColMatrix' (F : RowFunctional)
    [IsZeroDropInvariant F] (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {n k m : ℕ}
    (X : Matrix (Fin n) (Fin k) ℝ) (c : Fin k → ℝ) (d : Fin m → ℝ) :
    distanceMatrix F (appendCols (X + constColMatrix c) (constColMatrix d)) =
      distanceMatrix F X := by
  rw [distanceMatrix_appendCols_constColMatrix F h0, distanceMatrix_add_constColMatrix]

/-- Adding constant columns `constColMatrix c` to `X` and simultaneously adjoining constant columns
`constColMatrix d` leaves `distanceMatrix N` unchanged for any zero-drop-invariant row norm `N`. -/
theorem distanceMatrix_add_and_appendCols_constColMatrix (N : RowFunctional) [IsRowNorm N]
    [IsZeroDropInvariant N] {n k m : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (c : Fin k → ℝ)
    (d : Fin m → ℝ) :
    distanceMatrix N (appendCols (X + constColMatrix c) (constColMatrix d)) =
      distanceMatrix N X :=
  distanceMatrix_add_and_appendCols_constColMatrix' N IsRowNorm.apply_zero X c d

/-! ### Origin-fixing $N$-isometries and Mazur–Ulam invariance -/

/-- Type synonym for `Fin k → ℝ` equipped with the norm induced by a row norm `N`. -/
@[expose] def RowNormedVec (_N : RowFunctional) (k : ℕ) : Type :=
  Fin k → ℝ

/-- Embed a raw vector `v : Fin k → ℝ` into `RowNormedVec N k`. -/
def toRowNormedVec (N : RowFunctional) {k : ℕ} (v : Fin k → ℝ) : RowNormedVec N k :=
  v

/-- Project `v : RowNormedVec N k` back to `Fin k → ℝ`. -/
def ofRowNormedVec {N : RowFunctional} {k : ℕ} (v : RowNormedVec N k) : Fin k → ℝ :=
  v

/-- Unfolding lemma for `toRowNormedVec`. -/
theorem toRowNormedVec_def (N : RowFunctional) {k : ℕ} (v : Fin k → ℝ) :
    toRowNormedVec N v = v := by
  rfl

/-- Unfolding lemma for `ofRowNormedVec`. -/
theorem ofRowNormedVec_def {N : RowFunctional} {k : ℕ} (v : RowNormedVec N k) :
    ofRowNormedVec v = v := by
  rfl

/-- Left inverse identity `ofRowNormedVec (toRowNormedVec N v) = v`. -/
@[simp, grind =]
theorem ofRowNormedVec_toRowNormedVec (N : RowFunctional) {k : ℕ} (v : Fin k → ℝ) :
    ofRowNormedVec (toRowNormedVec N v) = v := by
  rfl

/-- Right inverse identity `toRowNormedVec N (ofRowNormedVec v) = v`. -/
@[simp, grind =]
theorem toRowNormedVec_ofRowNormedVec {N : RowFunctional} {k : ℕ} (v : RowNormedVec N k) :
    toRowNormedVec N (ofRowNormedVec v) = v := by
  rfl

@[instance_reducible]
private def rowNormedAddCommGroupBase (N : RowFunctional) (k : ℕ) :
    AddCommGroup (RowNormedVec N k) :=
  inferInstanceAs (AddCommGroup (Fin k → ℝ))

attribute [local instance] rowNormedAddCommGroupBase

@[instance_reducible]
private def rowNormedModuleBase (N : RowFunctional) (k : ℕ) :
    Module ℝ (RowNormedVec N k) :=
  inferInstanceAs (Module ℝ (Fin k → ℝ))

@[instance_reducible]
private def rowNormedNorm (N : RowFunctional) (k : ℕ) :
    Norm (RowNormedVec N k) where
  norm v := N (ofRowNormedVec v)

attribute [local instance] rowNormedModuleBase rowNormedNorm

private theorem rowNormedCore (N : RowFunctional) [IsRowNorm N] (k : ℕ) :
    NormedSpace.Core ℝ (RowNormedVec N k) where
  norm_nonneg v := apply_nonneg N (ofRowNormedVec v)
  norm_smul c v := IsRowNorm.map_smul (N := N) c (ofRowNormedVec v)
  norm_triangle v w := IsRowNorm.add_le (N := N) (ofRowNormedVec v) (ofRowNormedVec w)
  norm_eq_zero_iff _ := apply_eq_zero_iff N

/-- The `NormedAddCommGroup` structure on `RowNormedVec N k` induced by a row norm `N`. -/
@[instance_reducible]
noncomputable def rowNormedAddCommGroup (N : RowFunctional) [IsRowNorm N] (k : ℕ) :
    NormedAddCommGroup (RowNormedVec N k) :=
  NormedAddCommGroup.ofCore (rowNormedCore N k)

attribute [local instance] rowNormedAddCommGroup

/-- The `NormedSpace ℝ` structure on `RowNormedVec N k` induced by a row norm `N`. -/
@[instance_reducible]
noncomputable def rowNormedSpace (N : RowFunctional) [IsRowNorm N] (k : ℕ) :
    NormedSpace ℝ (RowNormedVec N k) :=
  NormedSpace.ofCore (rowNormedCore N k)

attribute [local instance] rowNormedSpace

private lemma ofRowNormedVec_sub (N : RowFunctional) {k : ℕ}
    (u v : RowNormedVec N k) :
    ofRowNormedVec (u - v) = ofRowNormedVec u - ofRowNormedVec v :=
  rfl

private lemma rowNormedVec_norm_eq (N : RowFunctional) {k : ℕ}
    (v : RowNormedVec N k) :
    ‖v‖ = N (ofRowNormedVec v) :=
  rfl

/-- Every origin-fixing `IsometryEquiv` between `RowNormedVec N k` and `RowNormedVec N j`
preserves differences by the Mazur–Ulam theorem
(`IsometryEquiv.toRealLinearIsometryEquivOfMapZero`). -/
theorem isometryEquiv_map_zero_sub (N : RowFunctional) [IsRowNorm N] {k j : ℕ}
    (Φ : RowNormedVec N k ≃ᵢ RowNormedVec N j) (h0 : Φ 0 = 0) (u v : RowNormedVec N k) :
    Φ (u - v) = Φ u - Φ v :=
  (Φ.toRealLinearIsometryEquivOfMapZero h0).map_sub u v

/-- If `Φ : RowNormedVec N k ≃ᵢ RowNormedVec N j` is an origin-fixing $N$-isometry and the rows of
`Y` are obtained by applying `Φ` to the rows of `X`, then `distanceMatrix N Y = distanceMatrix N X`
by the Mazur–Ulam theorem. -/
theorem distanceMatrix_of_isometryEquiv_map_zero (N : RowFunctional) [IsRowNorm N] {n k j : ℕ}
    (Φ : RowNormedVec N k ≃ᵢ RowNormedVec N j) (h0 : Φ 0 = 0)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin j) ℝ)
    (hXY : ∀ i, Y i = ofRowNormedVec (Φ (toRowNormedVec N (X i)))) :
    distanceMatrix N Y = distanceMatrix N X := by
  let L : RowNormedVec N k ≃ₗᵢ[ℝ] RowNormedVec N j := Φ.toRealLinearIsometryEquivOfMapZero h0
  ext a b
  rw [distanceMatrix_apply, distanceMatrix_apply, hXY b, hXY a, ← ofRowNormedVec_sub N,
    ← isometryEquiv_map_zero_sub N Φ h0, ← rowNormedVec_norm_eq N,
    ← IsometryEquiv.coe_toRealLinearIsometryEquivOfMapZero Φ h0, L.norm_map,
    rowNormedVec_norm_eq N, ofRowNormedVec_sub N,
    ofRowNormedVec_toRowNormedVec, ofRowNormedVec_toRowNormedVec]

/-- If an origin-fixing $N$-isometry `Φ` also preserves a second row functional `M`, then
transforming the rows of `X` by `Φ` simultaneously preserves `distanceMatrix M`. -/
theorem distanceMatrix_of_isometryEquiv_map_zero_of_preserve (N M : RowFunctional) [IsRowNorm N]
    {n k j : ℕ} (Φ : RowNormedVec N k ≃ᵢ RowNormedVec N j) (h0 : Φ 0 = 0)
    (hM : ∀ v : RowNormedVec N k, M (ofRowNormedVec (Φ v)) = M (ofRowNormedVec v))
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin j) ℝ)
    (hXY : ∀ i, Y i = ofRowNormedVec (Φ (toRowNormedVec N (X i)))) :
    distanceMatrix M Y = distanceMatrix M X := by
  ext a b
  rw [distanceMatrix_apply, distanceMatrix_apply, hXY b, hXY a, ← ofRowNormedVec_sub N,
    ← isometryEquiv_map_zero_sub N Φ h0, hM, ofRowNormedVec_sub N,
    ofRowNormedVec_toRowNormedVec, ofRowNormedVec_toRowNormedVec]

/-- Any `ℝ`-linear map `T : (Fin k → ℝ) →ₗ[ℝ] (Fin j → ℝ)` preserving `F` preserves
`distanceMatrix F` when applied row-wise to `X`. -/
theorem distanceMatrix_of_linear_isometry (F : RowFunctional) {n k j : ℕ}
    (T : (Fin k → ℝ) →ₗ[ℝ] (Fin j → ℝ)) (hT : ∀ v, F (T v) = F v)
    (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin j) ℝ)
    (hXY : ∀ i, Y i = T (X i)) :
    distanceMatrix F Y = distanceMatrix F X := by
  ext a b
  rw [distanceMatrix_apply, distanceMatrix_apply, hXY b, hXY a, ← map_sub, hT]

/-! ### Row removal and row permutation equivariance -/

/-- Removing the `i₀`-th row from `X : Matrix (Fin n) (Fin k) ℝ`, producing an
$(n - 1) \times k$ matrix. -/
def removeRow {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i₀ : Fin n) :
    Matrix (Fin (n - 1)) (Fin k) ℝ :=
  Matrix.of fun i l ↦ X (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩) l

/-- Unfolding lemma for `removeRow`. -/
theorem removeRow_def {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i₀ : Fin n) :
    removeRow X i₀ =
      Matrix.of fun i l ↦
        X (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩) l := by
  rfl

/-- Entrywise evaluation of `removeRow X i₀`. -/
@[simp, grind =]
theorem removeRow_apply {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (i₀ : Fin n) (i : Fin (n - 1))
    (l : Fin k) :
    removeRow X i₀ i l =
      X (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩) l := by
  rfl

/-- Removing both the `i₀`-th row and the `i₀`-th column from a square matrix
`A : Matrix (Fin n) (Fin n) ℝ`, producing an $(n - 1) \times (n - 1)$ matrix. -/
def removeRowCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦
    A (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
      (if j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩)

/-- Unfolding lemma for `removeRowCol`. -/
theorem removeRowCol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n) :
    removeRowCol A i₀ =
      Matrix.of fun i j ↦
        A (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
          (if j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `removeRowCol A i₀`. -/
@[simp, grind =]
theorem removeRowCol_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i₀ : Fin n)
    (i j : Fin (n - 1)) :
    removeRowCol A i₀ i j =
      A (if i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
        (if j.val < i₀.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩) := by
  rfl

/-- Removing the `i₀`-th row from `X` removes the `i₀`-th row and column from
`distanceMatrix F X`. -/
theorem distanceMatrix_removeRow (F : RowFunctional) {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ)
    (i₀ : Fin n) :
    distanceMatrix F (removeRow X i₀) = removeRowCol (distanceMatrix F X) i₀ := by
  ext i j
  rw [distanceMatrix_apply, removeRowCol_apply, distanceMatrix_apply]
  congr 1

/-- Multiplying `X` on the left by `σ.permMatrix ℝ` permutes the rows of `X` by `σ`. -/
@[simp, grind =]
theorem permMatrix_mul_apply {n k : ℕ} (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (l : Fin k) :
    (σ.permMatrix ℝ * X) i l = X (σ i) l := by
  rw [Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix]

/-- Conjugating a square matrix `A` by `σ.permMatrix ℝ` permutes both indices of `A` by `σ`. -/
theorem permMatrix_mul_mul_transpose_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) i j = A (σ i) (σ j) := by
  rw [Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix, Matrix.transpose_apply]

/-- Permuting the rows of `X` via `P := σ.permMatrix ℝ` transforms the distance matrix via
`distanceMatrix F (P * X) = P * distanceMatrix F X * Pᵀ`. -/
theorem distanceMatrix_permMatrix_mul (F : RowFunctional) {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin k) ℝ) :
    distanceMatrix F (σ.permMatrix ℝ * X) =
      σ.permMatrix ℝ * distanceMatrix F X * (σ.permMatrix ℝ)ᵀ := by
  ext i j
  rw [distanceMatrix_apply, permMatrix_mul_mul_transpose_apply, distanceMatrix_apply]
  congr 1
  ext l
  simp

/-! ### Monotonicity of $p$-norms $N_p \le N_q$ for $1 \le q \le p \le \infty$ -/

private lemma lpRowNorm_top_le_of_one_le {q : ℝ≥0∞} (hq : 1 ≤ q) {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm ⊤ v ≤ lpRowNorm q v := by
  rcases isEmpty_or_nonempty (Fin k) with hemp | hne
  · have := isRowNorm_lpRowNorm (le_top : (1 : ℝ≥0∞) ≤ ⊤)
    have := isRowNorm_lpRowNorm hq
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    rw [apply_zero' (lpRowNorm ⊤), apply_zero' (lpRowNorm q)]
  · rcases eq_or_ne q ⊤ with rfl | hq_ne_top
    · exact le_rfl
    · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_ne_top
      rw [lpRowNorm_top_apply, lpRowNorm_of_ne_top_apply hq0]
      refine ciSup_le fun i ↦ ?_
      have hterm : |v i| ^ q.toReal ≤ ∑ j : Fin k, |v j| ^ q.toReal :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) q.toReal)
          (Finset.mem_univ i)
      calc
        |v i| = (|v i| ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← Real.rpow_mul (abs_nonneg (v i)), mul_one_div_cancel hq0.ne', Real.rpow_one]
        _ ≤ (∑ j : Fin k, |v j| ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (v i)) q.toReal) hterm (by positivity)

/-- For $1 \le q \le p \le \infty$, the $\ell_p$ row norm is antitone in $p$:
`lpRowNorm p v ≤ lpRowNorm q v`. -/
theorem lpRowNorm_anti {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {k : ℕ} (v : Fin k → ℝ) :
    lpRowNorm p v ≤ lpRowNorm q v := by
  rcases eq_or_ne p ⊤ with rfl | hp_ne_top
  · exact lpRowNorm_top_le_of_one_le hq v
  · have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_ne_top hqp
    have hp : 1 ≤ p := hq.trans hqp
    have := isRowNorm_lpRowNorm hp
    have := isRowNorm_lpRowNorm hq
    by_cases hv : v = 0
    · subst hv
      rw [apply_zero' (lpRowNorm p), apply_zero' (lpRowNorm q)]
    · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_ne_top
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_ne_top
      have hqp_real : q.toReal ≤ p.toReal := (ENNReal.toReal_le_toReal hq_ne_top hp_ne_top).mpr hqp
      set M : ℝ := lpRowNorm q v
      have hM_pos : 0 < M := (apply_pos_iff (lpRowNorm q)).mpr hv
      have hM_eq : M = (∑ i : Fin k, |v i| ^ q.toReal) ^ (1 / q.toReal) :=
        lpRowNorm_of_ne_top_apply hq0 v
      have hM_rpow : M ^ q.toReal = ∑ i : Fin k, |v i| ^ q.toReal := by
        rw [hM_eq, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hcoord_le : ∀ i : Fin k, |v i| / M ≤ 1 := by
        intro i
        rw [div_le_one hM_pos]
        exact (le_ciSup (Finite.bddAbove_range fun j : Fin k ↦ |v j|) i).trans
          ((lpRowNorm_top_apply v).symm.trans_le (lpRowNorm_top_le_of_one_le hq v))
      have hsum_div : ∑ i : Fin k, (|v i| / M) ^ p.toReal ≤ 1 := by
        calc
          ∑ i : Fin k, (|v i| / M) ^ p.toReal ≤ ∑ i : Fin k, (|v i| / M) ^ q.toReal := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hvi : v i = 0
            · simp [hvi, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
            · exact Real.rpow_le_rpow_of_exponent_ge
                (div_pos (abs_pos.mpr hvi) hM_pos) (hcoord_le i) hqp_real
          _ = (∑ i : Fin k, |v i| ^ q.toReal) / M ^ q.toReal := by
            simp only [Real.div_rpow (abs_nonneg _) hM_pos.le, Finset.sum_div]
          _ = 1 := by
            rw [← hM_rpow, div_self (Real.rpow_pos_of_pos hM_pos q.toReal).ne']
      have hsum_le : ∑ i : Fin k, |v i| ^ p.toReal ≤ M ^ p.toReal := by
        have hdiv : (∑ i : Fin k, |v i| ^ p.toReal) / M ^ p.toReal ≤ 1 := by
          simpa only [Real.div_rpow (abs_nonneg _) hM_pos.le, Finset.sum_div] using hsum_div
        exact (div_le_one (Real.rpow_pos_of_pos hM_pos p.toReal)).mp hdiv
      rw [lpRowNorm_of_ne_top_apply hp0]
      calc
        (∑ i : Fin k, |v i| ^ p.toReal) ^ (1 / p.toReal) ≤ (M ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum_le (by positivity)
        _ = M := by
          rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-! ### Column-asymptotic limit theorems -/

/-- A real data matrix with `n` rows and an arbitrary finite number `k` of columns, modeling an
element of $M(n) = \bigcup_{k \ge 0} M(n \times k)$. -/
abbrev MatrixWithCols (n : ℕ) : Type :=
  Σ k : ℕ, Matrix (Fin n) (Fin k) ℝ

/-- An $m$-tuple of `n`-row matrices sharing a common column count `k`, modeling an element of
$M(n)^{m=}$. -/
abbrev EqualColTuple (n m : ℕ) : Type :=
  Σ k : ℕ, (Fin m → Matrix (Fin n) (Fin k) ℝ)

/-- Canonical embedding of an equal-column tuple `X : EqualColTuple n m` into
`Fin m → MatrixWithCols n`. -/
def embedEqualCol {n m : ℕ} (X : EqualColTuple n m) : Fin m → MatrixWithCols n :=
  fun i ↦ ⟨X.1, X.2 i⟩

/-- Unfolding lemma for `embedEqualCol`. -/
theorem embedEqualCol_def {n m : ℕ} (X : EqualColTuple n m) :
    embedEqualCol X = fun i ↦ ⟨X.1, X.2 i⟩ := by
  rfl

/-- Evaluating `embedEqualCol X` at index `i`. -/
@[simp, grind =]
theorem embedEqualCol_apply {n m : ℕ} (X : EqualColTuple n m) (i : Fin m) :
    embedEqualCol X i = ⟨X.1, X.2 i⟩ := by
  rfl

/-- Evaluating $H(X_1, \dots, X_m) = h(D(N_1, X_1), \dots, D(N_m, X_m))$ on an $m$-tuple of
`n`-row matrices with independent column counts. -/
def evalDistFunc {n m : ℕ} (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ)
    (N : Fin m → RowFunctional) (X : Fin m → MatrixWithCols n) : ℝ :=
  h fun i ↦ distanceMatrix (N i) (X i).2

/-- Unfolding lemma for `evalDistFunc`. -/
theorem evalDistFunc_def {n m : ℕ} (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ)
    (N : Fin m → RowFunctional) (X : Fin m → MatrixWithCols n) :
    evalDistFunc h N X = h fun i ↦ distanceMatrix (N i) (X i).2 := by
  rfl

/-- Evaluating $H(X_1, \dots, X_m) = h(D(N_1, X_1), \dots, D(N_m, X_m))$ on an equal-column
$m$-tuple `X : EqualColTuple n m`. -/
def evalDistFuncEqualCol {n m : ℕ} (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ)
    (N : Fin m → RowFunctional) (X : EqualColTuple n m) : ℝ :=
  h fun i ↦ distanceMatrix (N i) (X.2 i)

/-- Unfolding lemma for `evalDistFuncEqualCol`. -/
theorem evalDistFuncEqualCol_def {n m : ℕ} (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ)
    (N : Fin m → RowFunctional) (X : EqualColTuple n m) :
    evalDistFuncEqualCol h N X = h fun i ↦ distanceMatrix (N i) (X.2 i) := by
  rfl

/-- `evalDistFuncEqualCol h N X` agrees with `evalDistFunc h N (embedEqualCol X)`. -/
@[simp, grind =]
theorem evalDistFuncEqualCol_eq_evalDistFunc {n m : ℕ}
    (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ) (N : Fin m → RowFunctional)
    (X : EqualColTuple n m) :
    evalDistFuncEqualCol h N X = evalDistFunc h N (embedEqualCol X) := by
  rfl

/-- Padding `W : Matrix (Fin n) (Fin k) ℝ` with trailing zero columns to reach `k'` columns
(`k ≤ k'`). -/
def padZeroColsTo {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (k' : ℕ) (hk : k ≤ k') :
    Matrix (Fin n) (Fin k') ℝ :=
  (appendZeroCols (k' - k) W).submatrix id (finCongr (Nat.add_sub_of_le hk).symm)

/-- Unfolding lemma for `padZeroColsTo`. -/
theorem padZeroColsTo_def {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (k' : ℕ) (hk : k ≤ k') :
    padZeroColsTo W k' hk =
      (appendZeroCols (k' - k) W).submatrix id (finCongr (Nat.add_sub_of_le hk).symm) := by
  rfl

/-- Padding `W` with trailing zero columns via `padZeroColsTo` preserves `distanceMatrix F` for any
zero-drop-invariant functional `F` vanishing on zero vectors. -/
theorem distanceMatrix_padZeroColsTo (F : RowFunctional) [IsZeroDropInvariant F]
    (h0 : ∀ k, F (0 : Fin k → ℝ) = 0) {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (k' : ℕ)
    (hk : k ≤ k') :
    distanceMatrix F (padZeroColsTo W k' hk) = distanceMatrix F W := by
  have hsub :
      distanceMatrix F
          ((appendZeroCols (k' - k) W).submatrix id (finCongr (Nat.add_sub_of_le hk).symm)) =
        distanceMatrix F (appendZeroCols (k' - k) W) := by
    ext i j
    simp only [distanceMatrix_apply]
    refine apply_eq_of_nonzeroEntries_eq F h0 ?_
    rw [nonzeroEntries_def, nonzeroEntries_def]
    congr 1
    refine List.ext_getElem
      (by rw [List.length_ofFn, List.length_ofFn, Nat.add_sub_of_le hk]) fun idx h1 h2 ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    congr 1
  rw [padZeroColsTo_def, hsub]
  have hzero : (0 : Matrix (Fin n) (Fin (k' - k)) ℝ) = constColMatrix 0 := by
    ext i r
    simp
  rw [appendZeroCols_def, hzero, distanceMatrix_appendCols_constColMatrix F h0]

/-- Every `X : Fin m → MatrixWithCols n` can be padded with zero columns to an equal-column tuple
`Y : EqualColTuple n m` with `evalDistFuncEqualCol h N Y = evalDistFunc h N X`. -/
theorem exists_equalColTuple_eq_evalDistFunc {n m : ℕ}
    (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ) (N : Fin m → RowFunctional)
    (hN : ∀ i, IsRowNorm (N i)) (hDrop : ∀ i, IsZeroDropInvariant (N i))
    (X : Fin m → MatrixWithCols n) :
    ∃ Y : EqualColTuple n m, evalDistFuncEqualCol h N Y = evalDistFunc h N X := by
  let K : ℕ := Finset.univ.sup fun i ↦ (X i).1
  have hK : ∀ i, (X i).1 ≤ K := fun i ↦ Finset.le_sup (f := fun j ↦ (X j).1) (Finset.mem_univ i)
  refine ⟨⟨K, fun i ↦ padZeroColsTo (X i).2 K (hK i)⟩, ?_⟩
  simp only [evalDistFuncEqualCol_def, evalDistFunc_def]
  congr 1
  funext i
  have := hN i
  have := hDrop i
  exact distanceMatrix_padZeroColsTo (N i) IsRowNorm.apply_zero (X i).2 K (hK i)

/-- **Column-Asymptotic Limit Theorem (Independent Column Counts)**:
Assuming each `N i` is a zero-drop-invariant row norm, `evalDistFunc h N` has a limit `a : ℝ` as
the column counts tend to `∞` if and only if `evalDistFunc h N` is constant. -/
theorem hasColumnLimit_iff_const {n m : ℕ}
    (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ) (N : Fin m → RowFunctional)
    (hN : ∀ i, IsRowNorm (N i)) (hDrop : ∀ i, IsZeroDropInvariant (N i)) :
    (∃ a : ℝ, Tendsto (evalDistFunc h N) (Filter.pi fun _ ↦ comap Sigma.fst atTop) (𝓝 a)) ↔
      ∀ X Y : Fin m → MatrixWithCols n, evalDistFunc h N X = evalDistFunc h N Y := by
  constructor
  · rintro ⟨a, ha⟩
    have hval : ∀ X : Fin m → MatrixWithCols n, evalDistFunc h N X = a := by
      intro X
      by_contra hne
      have hpos : 0 < |evalDistFunc h N X - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [Metric.tendsto_nhds] at ha
      obtain ⟨I, _, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp (ha |evalDistFunc h N X - a| hpos)
      choose K hK using fun i ↦
        (Filter.eventually_comap.mp (ht_mem i)).exists_forall_of_atTop
      let Z : Fin m → MatrixWithCols n := fun i ↦ ⟨(X i).1 + K i, appendZeroCols (K i) (X i).2⟩
      have hZ_bound : Z ∈ I.pi t := fun i _ ↦ hK i ((X i).1 + K i) (Nat.le_add_left _ _) (Z i) rfl
      have hZ_dist : evalDistFunc h N Z = evalDistFunc h N X := by
        simp only [evalDistFunc_def, Z]
        congr 1
        funext i
        have := hN i
        have := hDrop i
        exact IsRowNorm.distanceMatrix_appendZeroCols (N i) (K i) (X i).2
      have hlt : dist (evalDistFunc h N Z) a < |evalDistFunc h N X - a| := ht_sub hZ_bound
      rw [hZ_dist, Real.dist_eq] at hlt
      exact lt_irrefl _ hlt
    intro X Y
    rw [hval X, hval Y]
  · intro hconst
    let X₀ : Fin m → MatrixWithCols n := fun _ ↦ ⟨0, 0⟩
    refine ⟨evalDistFunc h N X₀, ?_⟩
    have heq : evalDistFunc h N = fun _ ↦ evalDistFunc h N X₀ :=
      funext fun X ↦ hconst X X₀
    rw [heq]
    exact tendsto_const_nhds

/-- **Column-Asymptotic Limit Theorem (Equal-Column Tuples)**:
Assuming each `N i` is a zero-drop-invariant row norm, `evalDistFuncEqualCol h N` has a limit
`a : ℝ` as the common column count tends to `∞` if and only if `evalDistFuncEqualCol h N` is
constant. -/
theorem hasEqualColLimit_iff_const {n m : ℕ}
    (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ) (N : Fin m → RowFunctional)
    (hN : ∀ i, IsRowNorm (N i)) (hDrop : ∀ i, IsZeroDropInvariant (N i)) :
    (∃ a : ℝ, Tendsto (evalDistFuncEqualCol h N) (comap Sigma.fst atTop) (𝓝 a)) ↔
      ∀ X Y : EqualColTuple n m, evalDistFuncEqualCol h N X = evalDistFuncEqualCol h N Y := by
  constructor
  · rintro ⟨a, ha⟩
    have hval : ∀ X : EqualColTuple n m, evalDistFuncEqualCol h N X = a := by
      intro X
      by_contra hne
      have hpos : 0 < |evalDistFuncEqualCol h N X - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
      rw [Metric.tendsto_nhds] at ha
      obtain ⟨K, hK⟩ :=
        (Filter.eventually_comap.mp
          (ha |evalDistFuncEqualCol h N X - a| hpos)).exists_forall_of_atTop
      let Z : EqualColTuple n m := ⟨X.1 + K, fun i ↦ appendZeroCols K (X.2 i)⟩
      have hZ_dist : evalDistFuncEqualCol h N Z = evalDistFuncEqualCol h N X := by
        simp only [evalDistFuncEqualCol_def, Z]
        congr 1
        funext i
        have := hN i
        have := hDrop i
        exact IsRowNorm.distanceMatrix_appendZeroCols (N i) K (X.2 i)
      have hlt : dist (evalDistFuncEqualCol h N Z) a < |evalDistFuncEqualCol h N X - a| :=
        hK (X.1 + K) (Nat.le_add_left _ _) Z rfl
      rw [hZ_dist, Real.dist_eq] at hlt
      exact lt_irrefl _ hlt
    intro X Y
    rw [hval X, hval Y]
  · intro hconst
    refine ⟨evalDistFuncEqualCol h N ⟨0, fun _ ↦ 0⟩, ?_⟩
    have heq : evalDistFuncEqualCol h N = fun _ ↦ evalDistFuncEqualCol h N ⟨0, fun _ ↦ 0⟩ :=
      funext fun X ↦ hconst X ⟨0, fun _ ↦ 0⟩
    rw [heq]
    exact tendsto_const_nhds

/-- **Strictly Increasing Column-Sequence Limit Theorem**:
Assuming each `N i` is a zero-drop-invariant row norm, `a : ℝ` is the limit of
`fun r ↦ evalDistFuncEqualCol h N (S r)` along some sequence `S : ℕ → EqualColTuple n m` with
`StrictMono (fun r ↦ (S r).1)` if and only if `a ∈ closure (Set.range (evalDistFunc h N))`. -/
theorem isStrictIncSeqLimit_iff_mem_closure_range {n m : ℕ}
    (h : (Fin m → Matrix (Fin n) (Fin n) ℝ) → ℝ) (N : Fin m → RowFunctional)
    (hN : ∀ i, IsRowNorm (N i)) (hDrop : ∀ i, IsZeroDropInvariant (N i)) (a : ℝ) :
    (∃ S : ℕ → EqualColTuple n m,
        StrictMono (fun r ↦ (S r).1) ∧
          Tendsto (fun r ↦ evalDistFuncEqualCol h N (S r)) atTop (𝓝 a)) ↔
      a ∈ closure (Set.range (evalDistFunc h N)) := by
  constructor
  · rintro ⟨S, _, hlim⟩
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun r ↦ ?_)
    exact ⟨embedEqualCol (S r), evalDistFuncEqualCol_eq_evalDistFunc h N (S r)⟩
  · intro ha
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp ha
    choose W hW using hu_mem
    let k : ℕ → ℕ := Nat.rec
      (Finset.univ.sup fun i ↦ (W 0 i).1)
      (fun r kr ↦ max (kr + 1) (Finset.univ.sup fun i ↦ (W (r + 1) i).1))
    have hk_mono : StrictMono k := by
      refine strictMono_nat_of_lt_succ fun r ↦ ?_
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (k r)) (Nat.le_max_left _ _)
    have hk_ge : ∀ r i, (W r i).1 ≤ k r := by
      intro r i
      cases r with
      | zero => exact Finset.le_sup (f := fun j ↦ (W 0 j).1) (Finset.mem_univ i)
      | succ r =>
        exact (Finset.le_sup (f := fun j ↦ (W (r + 1) j).1) (Finset.mem_univ i)).trans
          (Nat.le_max_right _ _)
    refine ⟨fun r ↦ ⟨k r, fun i ↦ padZeroColsTo (W r i).2 (k r) (hk_ge r i)⟩, hk_mono, ?_⟩
    have heq :
        (fun r ↦
            evalDistFuncEqualCol h N ⟨k r, fun i ↦ padZeroColsTo (W r i).2 (k r) (hk_ge r i)⟩) =
          u := by
      ext r
      calc
        evalDistFuncEqualCol h N ⟨k r, fun i ↦ padZeroColsTo (W r i).2 (k r) (hk_ge r i)⟩ =
            evalDistFunc h N (W r) := by
          simp only [evalDistFuncEqualCol_def, evalDistFunc_def]
          congr 1
          funext i
          have := hN i
          have := hDrop i
          exact distanceMatrix_padZeroColsTo (N i) IsRowNorm.apply_zero (W r i).2 (k r) (hk_ge r i)
        _ = u r := hW r
    rw [heq]
    exact hu_lim

end Papers.arxiv_2411_12082
