module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v1),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul

/-!
# Definitions for Coordinate Descent on Pointwise Maxima of Affine Functions

Core definitions for coordinate descent minimizing the pointwise maximum of affine functions
$f(x) = \max_{i \in [m]} (Ax + b)_i$, the active-slope surrogate $g_j(x)$, Algorithm 1,
slope bounds $(c, C)$, and the lexicographic exponential energy $E_k(y)$.

## Main declarations

- `Papers.arxiv_2403_07004.affineValue`: $i$-th affine component $(Ax + b)_i$.
- `Papers.arxiv_2403_07004.maxAffineObj`: pointwise maximum objective $f(x)$.
- `Papers.arxiv_2403_07004.SignConsistent`: column sign-consistency condition on $A$.
- `Papers.arxiv_2403_07004.activeMaxAffineObj`: active-slope surrogate $g_j(x)$.
- `Papers.arxiv_2403_07004.IsCoordFixedPoint`: coordinate-wise stationarity condition.
- `Papers.arxiv_2403_07004.coordMin`, `coordStep`, `coordSweep`, `sweepEta`, `coordDescentIter`:
  coordinate update, cyclic sweep, step residual, and outer iteration sequence of Algorithm 1.
- `Papers.arxiv_2403_07004.minNonzeroSlope`, `maxSlope`: extremal nonzero and overall slopes.
- `Papers.arxiv_2403_07004.lexExpEnergyPerm`, `lexExpEnergy`: lexicographic exponential energy
  $E_k(y, \pi)$ and $E_k(y)$.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v1`):
  Equations `\ref{eq:fun}`, `\ref{eq:N-scons}`, `\ref{eq:phi}`, `\ref{eq:fixedpt-x}`,
  `\ref{eq:slopes}`, `\ref{eq:lex-energy}`, Assumption `\ref{technical_assumption}`,
  Algorithm `\ref{alg:maxaff}`, Definition `\ref{def:energy}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix

public section

/-- The `i`-th affine function `(A *ᵥ x + b) i` in `f(x) = max_i (A x + b)_i`. -/
def affineValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  (A *ᵥ x + b) i

lemma affineValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    affineValue A b x i = (A *ᵥ x + b) i := by rfl

@[simp]
lemma affineValue_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    affineValue A b x i = ∑ k : Fin n, A i k * x k + b i := by
  simp [affineValue, Matrix.mulVec, dotProduct]

/-- Pointwise maximum of affine functions `f(x) = max_{i ∈ Fin m} (A x + b)_i`. -/
def maxAffineObj {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (affineValue A b x)

lemma maxAffineObj_def {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    maxAffineObj A b x = Finset.univ.sup' Finset.univ_nonempty (affineValue A b x) := by rfl

lemma affineValue_le_maxAffineObj {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    affineValue A b x i ≤ maxAffineObj A b x :=
  Finset.le_sup' (affineValue A b x) (Finset.mem_univ i)

lemma maxAffineObj_le_iff {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) {r : ℝ} :
    maxAffineObj A b x ≤ r ↔ ∀ i : Fin m, affineValue A b x i ≤ r := by
  simp [maxAffineObj]

/-- Column sign consistency of `A`: every column contains both a strictly negative entry and
a strictly positive entry. -/
def SignConsistent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, (∃ i : Fin m, A i j < 0) ∧ (∃ i : Fin m, A i j > 0)

lemma signConsistent_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    SignConsistent A ↔ ∀ j : Fin n, (∃ i : Fin m, A i j < 0) ∧ (∃ i : Fin m, A i j > 0) :=
  Iff.rfl

/-- Finset of row indices `i` with `A i j < 0`. -/
noncomputable def negSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ A i j < 0

/-- Finset of row indices `i` with `A i j > 0`. -/
noncomputable def posSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ A i j > 0

/-- Finset of row indices `i` with `A i j ≠ 0`. -/
noncomputable def nonzeroSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0

@[simp]
lemma mem_negSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    i ∈ negSlopeFinset A j ↔ A i j < 0 := by
  classical
  simp [negSlopeFinset]

@[simp]
lemma mem_posSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    i ∈ posSlopeFinset A j ↔ A i j > 0 := by
  classical
  simp [posSlopeFinset]

@[simp]
lemma mem_nonzeroSlopeFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    i ∈ nonzeroSlopeFinset A j ↔ A i j ≠ 0 := by
  classical
  simp [nonzeroSlopeFinset]

lemma SignConsistent.negSlopeFinset_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (j : Fin n) : (negSlopeFinset A j).Nonempty := by
  rcases (hA j).1 with ⟨i, hi⟩
  exact ⟨i, (mem_negSlopeFinset A j i).mpr hi⟩

lemma SignConsistent.posSlopeFinset_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (j : Fin n) : (posSlopeFinset A j).Nonempty := by
  rcases (hA j).2 with ⟨i, hi⟩
  exact ⟨i, (mem_posSlopeFinset A j i).mpr hi⟩

lemma SignConsistent.nonzeroSlopeFinset_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (j : Fin n) : (nonzeroSlopeFinset A j).Nonempty := by
  rcases hA.negSlopeFinset_nonempty j with ⟨i, hi⟩
  exact ⟨i, (mem_nonzeroSlopeFinset A j i).mpr (ne_of_lt ((mem_negSlopeFinset A j i).mp hi))⟩

lemma SignConsistent.neZero_rows {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) : NeZero m := by
  rcases (hA ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).1 with ⟨i, _⟩
  exact ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Active-slope surrogate `g_j(x) = max_{i : A i j ≠ 0} (A x + b)_i` ignoring affine terms
independent of `x_j`. Defaults to `0` if column `j` is identically zero. -/
noncomputable def activeMaxAffineObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  if h : (nonzeroSlopeFinset A j).Nonempty then
    (nonzeroSlopeFinset A j).sup' h (affineValue A b x)
  else
    0

lemma activeMaxAffineObj_eq_sup' {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    activeMaxAffineObj A b j x =
      (nonzeroSlopeFinset A j).sup' (hA.nonzeroSlopeFinset_nonempty j) (affineValue A b x) := by
  rw [activeMaxAffineObj]
  split_ifs with h
  · rfl
  · exact absurd (hA.nonzeroSlopeFinset_nonempty j) h

/-- Maximum of affine terms with strictly negative slope in coordinate `j`. -/
noncomputable def negSlopeMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  if h : (negSlopeFinset A j).Nonempty then
    (negSlopeFinset A j).sup' h (affineValue A b x)
  else
    0

/-- Maximum of affine terms with strictly positive slope in coordinate `j`. -/
noncomputable def posSlopeMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  if h : (posSlopeFinset A j).Nonempty then
    (posSlopeFinset A j).sup' h (affineValue A b x)
  else
    0

lemma negSlopeMax_eq_sup' {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    negSlopeMax A b j x =
      (negSlopeFinset A j).sup' (hA.negSlopeFinset_nonempty j) (affineValue A b x) := by
  rw [negSlopeMax]
  split_ifs with h
  · rfl
  · exact absurd (hA.negSlopeFinset_nonempty j) h

lemma posSlopeMax_eq_sup' {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) (b : Fin m → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    posSlopeMax A b j x =
      (posSlopeFinset A j).sup' (hA.posSlopeFinset_nonempty j) (affineValue A b x) := by
  rw [posSlopeMax]
  split_ifs with h
  · rfl
  · exact absurd (hA.posSlopeFinset_nonempty j) h

/-- Coordinate stationarity condition at coordinate `j`:
`max_{i : A i j < 0} (A x + b)_i = max_{i : A i j > 0} (A x + b)_i`. -/
def IsCoordFixedPointAt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : Prop :=
  negSlopeMax A b j x = posSlopeMax A b j x

lemma isCoordFixedPointAt_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    IsCoordFixedPointAt A b x j ↔ negSlopeMax A b j x = posSlopeMax A b j x :=
  Iff.rfl

/-- Global fixed-point condition of Algorithm 1: coordinate stationarity holds for every `j`. -/
def IsCoordFixedPoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, IsCoordFixedPointAt A b x j

lemma isCoordFixedPoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    IsCoordFixedPoint A b x ↔ ∀ j : Fin n, IsCoordFixedPointAt A b x j :=
  Iff.rfl

/-- Exact coordinate update `x^*_j` balancing the negative-slope and positive-slope maxima of
`t ↦ g_j(Function.update x j t)`. -/
noncomputable def coordMin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  Classical.epsilon fun t : ℝ ↦ IsCoordFixedPointAt A b (Function.update x j t) j

lemma coordMin_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin n) :
    coordMin A b x j =
      Classical.epsilon fun t : ℝ ↦ IsCoordFixedPointAt A b (Function.update x j t) j := by rfl

/-- Single inner coordinate update `x ↦ Function.update x j (coordMin A b x j)`. -/
noncomputable def coordStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x j (coordMin A b x j)

lemma coordStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    coordStep A b j x = Function.update x j (coordMin A b x j) := by rfl

@[simp]
lemma coordStep_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    coordStep A b j x j = coordMin A b x j := by
  simp [coordStep]

@[simp]
lemma coordStep_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {j k : Fin n} (hjk : k ≠ j) (x : Fin n → ℝ) :
    coordStep A b j x k = x k := by
  simp [coordStep, hjk]

/-- Partial cyclic sweep updating coordinates `0, ..., k - 1` in order. -/
noncomputable def coordSweepPrefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (k : ℕ) → k ≤ n → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, x => x
  | k + 1, hk, x => coordStep A b ⟨k, hk⟩ (coordSweepPrefix A b k (Nat.le_of_lt hk) x)

@[simp]
lemma coordSweepPrefix_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (h0 : 0 ≤ n) (x : Fin n → ℝ) :
    coordSweepPrefix A b 0 h0 x = x := by rfl

@[simp]
lemma coordSweepPrefix_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk : k + 1 ≤ n) (x : Fin n → ℝ) :
    coordSweepPrefix A b (k + 1) hk x =
      coordStep A b ⟨k, hk⟩ (coordSweepPrefix A b k (Nat.le_of_lt hk) x) := by rfl

/-- One full outer cyclic sweep of Algorithm 1 over all coordinates `j ∈ Fin n`. -/
noncomputable def coordSweep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  coordSweepPrefix A b n le_rfl x

lemma coordSweep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    coordSweep A b x = coordSweepPrefix A b n le_rfl x := by rfl

/-- Maximum coordinate change accumulated during the first `k` inner steps of a sweep. -/
noncomputable def sweepEtaPrefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (k : ℕ) → k ≤ n → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, hk, x =>
    let xPrev := coordSweepPrefix A b k (Nat.le_of_lt hk) x
    max |xPrev ⟨k, hk⟩ - coordMin A b xPrev ⟨k, hk⟩|
      (sweepEtaPrefix A b k (Nat.le_of_lt hk) x)

@[simp]
lemma sweepEtaPrefix_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (h0 : 0 ≤ n) (x : Fin n → ℝ) :
    sweepEtaPrefix A b 0 h0 x = 0 := by rfl

@[simp]
lemma sweepEtaPrefix_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk : k + 1 ≤ n) (x : Fin n → ℝ) :
    sweepEtaPrefix A b (k + 1) hk x =
      max |coordSweepPrefix A b k (Nat.le_of_lt hk) x ⟨k, hk⟩ -
          coordMin A b (coordSweepPrefix A b k (Nat.le_of_lt hk) x) ⟨k, hk⟩|
        (sweepEtaPrefix A b k (Nat.le_of_lt hk) x) := by rfl

/-- Outer sweep residual `η = max_{j ∈ Fin n} |x_j - x^*_j|` computed during one pass of
Algorithm 1 starting from `x`. -/
noncomputable def sweepEta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sweepEtaPrefix A b n le_rfl x

lemma sweepEta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    sweepEta A b x = sweepEtaPrefix A b n le_rfl x := by rfl

/-- Sequence of outer iterates `x^(t)` generated by Algorithm 1 from initial point `x₀`. -/
noncomputable def coordDescentIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => x₀
  | t + 1 => coordSweep A b (coordDescentIter A b x₀ t)

@[simp]
lemma coordDescentIter_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) :
    coordDescentIter A b x₀ 0 = x₀ := by rfl

@[simp]
lemma coordDescentIter_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (t : ℕ) :
    coordDescentIter A b x₀ (t + 1) = coordSweep A b (coordDescentIter A b x₀ t) := by rfl

/-- Finset of index pairs `(i, j)` where `A i j ≠ 0`. -/
noncomputable def nonzeroEntryFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset (Fin m × Fin n) := by
  classical
  exact Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ 0

@[simp]
lemma mem_nonzeroEntryFinset {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    p ∈ nonzeroEntryFinset A ↔ A p.1 p.2 ≠ 0 := by
  classical
  simp [nonzeroEntryFinset]

lemma SignConsistent.nonzeroEntryFinset_nonempty {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : SignConsistent A) :
    (nonzeroEntryFinset A).Nonempty := by
  let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rcases hA.nonzeroSlopeFinset_nonempty j0 with ⟨i, hi⟩
  exact ⟨(i, j0), (mem_nonzeroEntryFinset A (i, j0)).mpr ((mem_nonzeroSlopeFinset A j0 i).mp hi)⟩

/-- Minimal nonzero absolute slope `c = min_{i, j : A i j ≠ 0} |A i j|`. Defaults to `1`
when `A = 0`. -/
noncomputable def minNonzeroSlope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (nonzeroEntryFinset A).Nonempty then
    (nonzeroEntryFinset A).inf' h fun p ↦ |A p.1 p.2|
  else
    1

/-- Maximal absolute slope `C = max_{i, j} |A i j|`. Defaults to `1` when `m * n = 0`. -/
noncomputable def maxSlope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m × Fin n)).Nonempty then
    Finset.univ.sup' h fun p ↦ |A p.1 p.2|
  else
    1

lemma minNonzeroSlope_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < minNonzeroSlope A := by
  rw [minNonzeroSlope]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact abs_pos.mpr ((mem_nonzeroEntryFinset A p).mp hp)
  · exact zero_lt_one

lemma minNonzeroSlope_le_abs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    minNonzeroSlope A ≤ |A i j| := by
  have hp : (i, j) ∈ nonzeroEntryFinset A := (mem_nonzeroEntryFinset A (i, j)).mpr hij
  rw [minNonzeroSlope]
  split_ifs with h
  · exact Finset.inf'_le (fun p : Fin m × Fin n ↦ |A p.1 p.2|) hp
  · exact absurd ⟨(i, j), hp⟩ h

lemma abs_le_maxSlope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |A i j| ≤ maxSlope A := by
  have hp : (i, j) ∈ (Finset.univ : Finset (Fin m × Fin n)) := Finset.mem_univ _
  rw [maxSlope]
  split_ifs with h
  · exact Finset.le_sup' (fun p : Fin m × Fin n ↦ |A p.1 p.2|) hp
  · exact absurd ⟨(i, j), hp⟩ h

lemma minNonzeroSlope_le_maxSlope {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : SignConsistent A) : minNonzeroSlope A ≤ maxSlope A := by
  rcases hA.nonzeroEntryFinset_nonempty with ⟨⟨i, j⟩, hp⟩
  have hij : A i j ≠ 0 := (mem_nonzeroEntryFinset A (i, j)).mp hp
  exact le_trans (minNonzeroSlope_le_abs hij) (abs_le_maxSlope A i j)

/-- Permutation-indexed exponential sum `E_k(y, π) = ∑_{i ∈ Fin m} k^(i + 1) * y (π i)`. -/
def lexExpEnergyPerm {m : ℕ} (k : ℝ) (y : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ i : Fin m, k ^ ((i : ℕ) + 1) * y (π i)

lemma lexExpEnergyPerm_def {m : ℕ} (k : ℝ) (y : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    lexExpEnergyPerm k y π = ∑ i : Fin m, k ^ ((i : ℕ) + 1) * y (π i) := by rfl

/-- Lexicographic exponential energy `E_k(y) = max_{π : Equiv.Perm (Fin m)} E_k(y, π)`. -/
def lexExpEnergy {m : ℕ} (k : ℝ) (y : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (lexExpEnergyPerm k y)

lemma lexExpEnergy_def {m : ℕ} (k : ℝ) (y : Fin m → ℝ) :
    lexExpEnergy k y = Finset.univ.sup' Finset.univ_nonempty (lexExpEnergyPerm k y) := by rfl

lemma lexExpEnergyPerm_le_lexExpEnergy {m : ℕ} (k : ℝ) (y : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    lexExpEnergyPerm k y π ≤ lexExpEnergy k y :=
  Finset.le_sup' (lexExpEnergyPerm k y) (Finset.mem_univ π)

/-- Boundedness below of the energy `E_{1 + C/c}(A x^(t) + b)` along Algorithm 1. -/
def IsEnergyBounded {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) : Prop :=
  BddBelow (Set.range fun t : ℕ ↦
    lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
      (A *ᵥ coordDescentIter A b x₀ t + b))

lemma isEnergyBounded_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) :
    IsEnergyBounded A b x₀ ↔
      ∃ B : ℝ, ∀ t : ℕ,
        B ≤ lexExpEnergy (1 + maxSlope A / minNonzeroSlope A)
              (A *ᵥ coordDescentIter A b x₀ t + b) := by
  simp [IsEnergyBounded, bddBelow_def]

end

end Papers.arxiv_2403_07004
