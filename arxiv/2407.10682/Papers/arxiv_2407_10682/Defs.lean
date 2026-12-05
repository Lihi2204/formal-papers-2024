module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohei Oshida, "Ghost-OSD Method on
   Numerical Max-Plus Algebra", arXiv:2407.10682, https://arxiv.org/abs/2407.10682. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Algebra.Tropical.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Foundations for the Ghost-OSD Method on Numerical Max-Plus Algebra

This module defines the foundational objects for the Ghost-OSD method on max-plus matrices:

1. **Max-Plus Algebra and Honest Matrices**:
   Over the max-plus semiring `MaxTropical (WithBot ℝ)` (where `0 = MaxTropical.trop ⊥`
   represents `-∞`, `+` is `max`, and `*` is real addition), an *honest matrix* of order `2 * m + 1`
   (`m ≥ 2`) is a square matrix `A` whose finite entries lie strictly on the first cyclic
   subdiagonal `(j + 1, j)` with strictly positive real weights and the second cyclic subdiagonal
   `(j + 2, j)` with strictly negative real weights.
2. **Powers, Cycle Weights, Band Bounds, and Column Support**:
   Defines the shifted matrix powers `ghostPower A k = A ^ (k + 1)`, the fundamental `+1`-cycle
   weight `cycleWeight A`, the band boundary sequences `bandLower m k` and `bandUpper m k`, the
   two-entry column vectors `honestColVec`, and the column support `matSupport`.
3. **Associated Weighted Digraph and Walk-Weight Bridge**:
   Defines the directed graph `honestDigraph m` on `Fin (2 * m + 1)` with edges `u → u + 1` and
   `u → u + 2`, directed walks via `TauCeti.ArrowWalk`, and the tropical walk-weight bridge
   relating `(A ^ k) i j` to walks of length `k` from `j` to `i`.
4. **Perfection Index**:
   Defines `IsPerfect A p`, characterizing `p > 1` as the minimal power at which every entry of
   `A ^ p` is finite.

## Main declarations

* `MaxPlus`, `maxPlusEps`, `maxPlusOfReal`
* `IsHonestMatrix`, `honestMatrixOfWeights`, `exists_isHonestMatrix`
* `ghostPower`, `cycleWeight`, `cycleWeightMaxPlus`, `bandLower`, `bandUpper`
* `honestColVec`, `vecSupportCount`, `matSupport`, `exampleSupportMatrix`
* `honestDigraph`, `walkTropicalWeight`, `walkRealWeight`, `seqRealWeight`, `walkToBoolSeq`,
  `boolSeqToWalk`
* `pow_entry_eq_sum_seq`, `pow_entry_ne_zero_iff_exists_walk`, `pow_entry_ne_zero_iff_exists_count`,
  `IsPerfect`

## Source correspondence

* Section 1 (eq. (1.0.1), Theorem 1.1, Theorem 1.2): `IsHonestMatrix`, `ghostPower`,
  `cycleWeight`, `bandLower`, `bandUpper`.
* Section 2 (eqs. (2.0.1)–(2.0.3), Definition 2.1, Example 2.2):
  `honestColVec`, `vecSupportCount`, `matSupport`, `exampleSupportMatrix`, `honestDigraph`,
  `pow_entry_eq_sum_seq`, `pow_entry_ne_zero_iff_exists_walk`.
* Section 4 (Definition 4.1): `IsPerfect`.
-/

@[expose] public section

open Finset TauCeti

namespace Papers.arxiv_2407_10682

/-! ### Max-plus scalars, honest matrices, and band parameters -/

/-- The max-plus semiring carrier `ℝ ∪ {-∞}` modeled by `MaxTropical (WithBot ℝ)`, where `0` is
`-∞`, `1` is real `0`, `+` is `max`, and `*` is real addition. -/
abbrev MaxPlus : Type := MaxTropical (WithBot ℝ)

/-- The tropical zero element `-∞` (`ε`) in `MaxPlus`. -/
def maxPlusEps : MaxPlus := 0

/-- Embed a real number `r : ℝ` into `MaxPlus`. -/
def maxPlusOfReal (r : ℝ) : MaxPlus := MaxTropical.trop (r : WithBot ℝ)

@[simp, grind =]
theorem maxPlusOfReal_inj {r s : ℝ} : maxPlusOfReal r = maxPlusOfReal s ↔ r = s := by
  simp [maxPlusOfReal]

@[simp]
theorem maxPlusOfReal_ne_zero (r : ℝ) : maxPlusOfReal r ≠ 0 := by
  simp [maxPlusOfReal]

@[simp, grind =]
theorem maxPlusOfReal_add (r s : ℝ) :
    maxPlusOfReal (r + s) = maxPlusOfReal r * maxPlusOfReal s := by
  rw [maxPlusOfReal, maxPlusOfReal, maxPlusOfReal, WithBot.coe_add, MaxTropical.trop_add]

@[simp, grind =]
theorem maxPlusOfReal_le_iff {r s : ℝ} : maxPlusOfReal r ≤ maxPlusOfReal s ↔ r ≤ s := by
  rw [maxPlusOfReal, maxPlusOfReal, ← MaxTropical.untrop_le_iff,
    MaxTropical.untrop_trop, MaxTropical.untrop_trop, WithBot.coe_le_coe]

@[simp, grind =]
theorem maxPlusOfReal_lt_iff {r s : ℝ} : maxPlusOfReal r < maxPlusOfReal s ↔ r < s := by
  rw [maxPlusOfReal, maxPlusOfReal, ← MaxTropical.untrop_lt_iff,
    MaxTropical.untrop_trop, MaxTropical.untrop_trop, WithBot.coe_lt_coe]

/-- A square matrix `A` of order `2 * m + 1` over `MaxPlus` is an *honest matrix* (with step
width `2`) when for every column `j`, `A (j + 1) j` is a strictly positive real number,
`A (j + 2) j` is a strictly negative real number, and all other entries equal `0` (`-∞`). -/
def IsHonestMatrix {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) : Prop :=
  (∀ j : Fin (2 * m + 1), ∃ r : ℝ, 0 < r ∧ A (j + 1) j = maxPlusOfReal r) ∧
  (∀ j : Fin (2 * m + 1), ∃ r : ℝ, r < 0 ∧ A (j + 2) j = maxPlusOfReal r) ∧
  (∀ i j : Fin (2 * m + 1), i ≠ j + 1 → i ≠ j + 2 → A i j = 0)

theorem isHonestMatrix_def {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) :
    IsHonestMatrix A ↔
      (∀ j : Fin (2 * m + 1), ∃ r : ℝ, 0 < r ∧ A (j + 1) j = maxPlusOfReal r) ∧
      (∀ j : Fin (2 * m + 1), ∃ r : ℝ, r < 0 ∧ A (j + 2) j = maxPlusOfReal r) ∧
      (∀ i j : Fin (2 * m + 1), i ≠ j + 1 → i ≠ j + 2 → A i j = 0) :=
  Iff.rfl

/-- Construct an honest matrix of order `2 * m + 1` (`m ≥ 2`) from strictly positive `+1`-step
weights `w₁` and strictly negative `+2`-step weights `w₂`. -/
noncomputable def honestMatrixOfWeights (m : ℕ) (w₁ w₂ : Fin (2 * m + 1) → ℝ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus :=
  Matrix.of fun i j ↦
    if i = j + 1 then maxPlusOfReal (w₁ j)
    else if i = j + 2 then maxPlusOfReal (w₂ j)
    else 0

theorem honestMatrixOfWeights_apply (m : ℕ) (w₁ w₂ : Fin (2 * m + 1) → ℝ)
    (i j : Fin (2 * m + 1)) :
    honestMatrixOfWeights m w₁ w₂ i j =
      if i = j + 1 then maxPlusOfReal (w₁ j)
      else if i = j + 2 then maxPlusOfReal (w₂ j)
      else 0 :=
  rfl

theorem fin_add_one_ne_add_two {m : ℕ} (hm : 2 ≤ m) (j : Fin (2 * m + 1)) :
    j + 1 ≠ j + 2 := by
  intro h
  have h1 : (1 : Fin (2 * m + 1)) = 2 := add_left_cancel h
  have hval : (1 : Fin (2 * m + 1)).val = (2 : Fin (2 * m + 1)).val := congrArg Fin.val h1
  have hlt1 : 1 < 2 * m + 1 := by omega
  have hlt2 : 2 < 2 * m + 1 := by omega
  simp [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval

/-- Any weight functions `w₁ > 0` and `w₂ < 0` on `Fin (2 * m + 1)` (`m ≥ 2`) yield an honest
matrix. -/
theorem isHonestMatrix_ofWeights {m : ℕ} (hm : 2 ≤ m) {w₁ w₂ : Fin (2 * m + 1) → ℝ}
    (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ j, w₂ j < 0) :
    IsHonestMatrix (honestMatrixOfWeights m w₁ w₂) := by
  refine ⟨fun j ↦ ⟨w₁ j, hw₁ j, ?_⟩, fun j ↦ ⟨w₂ j, hw₂ j, ?_⟩, fun i j h1 h2 ↦ ?_⟩
  · simp [honestMatrixOfWeights_apply]
  · have hne : j + 2 ≠ j + 1 := (fin_add_one_ne_add_two hm j).symm
    simp [honestMatrixOfWeights_apply, hne]
  · simp [honestMatrixOfWeights_apply, h1, h2]

/-- Every dimension `2 * m + 1` with `m ≥ 2` admits an explicit honest matrix. -/
theorem exists_isHonestMatrix (m : ℕ) (hm : 2 ≤ m) :
    ∃ A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus, IsHonestMatrix A :=
  ⟨honestMatrixOfWeights m (fun _ ↦ 1) (fun _ ↦ -1),
    isHonestMatrix_ofWeights hm (fun _ ↦ zero_lt_one) (fun _ ↦ neg_one_lt_zero)⟩

/-- Shifted max-plus matrix power `X(k) := A ^ (k + 1)` for `k : ℕ`. -/
noncomputable def ghostPower {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) (k : ℕ) :
    Matrix (Fin n) (Fin n) MaxPlus :=
  A ^ (k + 1)

theorem ghostPower_def {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) (k : ℕ) :
    ghostPower A k = A ^ (k + 1) :=
  rfl

@[simp]
theorem ghostPower_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) :
    ghostPower A 0 = A := by
  simp [ghostPower]

theorem ghostPower_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) (k : ℕ) :
    ghostPower A (k + 1) = ghostPower A k * A := by
  simp [ghostPower, pow_succ]

/-- Extract the underlying real value of a `MaxPlus` element (defaulting to `0` at `-∞`). -/
noncomputable def maxPlusToReal (x : MaxPlus) : ℝ :=
  WithBot.recBotCoe 0 id (MaxTropical.untrop x)

@[simp]
theorem maxPlusToReal_ofReal (r : ℝ) : maxPlusToReal (maxPlusOfReal r) = r :=
  rfl

/-- The fundamental `+1`-Hamiltonian cycle weight `L = ∑ j, A (j + 1) j` as a real number. -/
noncomputable def cycleWeight {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) : ℝ :=
  ∑ j : Fin (2 * m + 1), maxPlusToReal (A (j + 1) j)

/-- The fundamental `+1`-Hamiltonian cycle weight embedded into `MaxPlus`. -/
noncomputable def cycleWeightMaxPlus {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) : MaxPlus :=
  maxPlusOfReal (cycleWeight A)

theorem cycleWeightMaxPlus_eq_prod {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    cycleWeightMaxPlus A = ∏ j : Fin (2 * m + 1), A (j + 1) j := by
  choose w₁ _ hw₁_eq using hA.1
  have hsum : cycleWeight A = ∑ j : Fin (2 * m + 1), w₁ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hw₁_eq j, maxPlusToReal_ofReal]
  rw [cycleWeightMaxPlus, hsum]
  induction (Finset.univ : Finset (Fin (2 * m + 1))) using Finset.cons_induction with
  | empty => simp [maxPlusOfReal]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons, maxPlusOfReal_add, ih, hw₁_eq a]

theorem cycleWeight_pos {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    0 < cycleWeight A := by
  choose w₁ hw₁_pos hw₁_eq using hA.1
  have hsum : cycleWeight A = ∑ j : Fin (2 * m + 1), w₁ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hw₁_eq j, maxPlusToReal_ofReal]
  rw [hsum]
  exact Finset.sum_pos (fun j _ ↦ hw₁_pos j) Finset.univ_nonempty

/-- The total `+2`-Hamiltonian cycle weight `∑ j, A (j + 2) j` as a real number. -/
noncomputable def shortcutCycleWeight {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) : ℝ :=
  ∑ j : Fin (2 * m + 1), maxPlusToReal (A (j + 2) j)

theorem shortcutCycleWeight_neg {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    shortcutCycleWeight A < 0 := by
  choose w₂ hw₂_neg hw₂_eq using hA.2.1
  have hsum : shortcutCycleWeight A = ∑ j : Fin (2 * m + 1), w₂ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hw₂_eq j, maxPlusToReal_ofReal]
  rw [hsum]
  exact Finset.sum_neg (fun j _ ↦ hw₂_neg j) Finset.univ_nonempty

/-- Lower band boundary sequence `β₁(k) = 2 * (m + 1) - 2 * k - 3` (1-based index convention). -/
def bandLower (m k : ℕ) : ℤ :=
  2 * ((m : ℤ) + 1) - 2 * (k : ℤ) - 3

/-- Upper band boundary sequence `β₂(k) = 2 * (m + 1) - k` (1-based index convention). -/
def bandUpper (m k : ℕ) : ℤ :=
  2 * ((m : ℤ) + 1) - (k : ℤ)

theorem bandLower_def (m k : ℕ) : bandLower m k = 2 * ((m : ℤ) + 1) - 2 * (k : ℤ) - 3 :=
  rfl

theorem bandUpper_def (m k : ℕ) : bandUpper m k = 2 * ((m : ℤ) + 1) - (k : ℤ) :=
  rfl

/-! ### Column vector decomposition and matrix support -/

/-- Two-entry column vector `u_i(a, b)` of length `2 * m + 1` having `a` at `i + 1`, `b` at
`i + 2`, and `0` (`-∞`) elsewhere. -/
noncomputable def honestColVec (m : ℕ) (i : Fin (2 * m + 1)) (a b : MaxPlus) :
    Fin (2 * m + 1) → MaxPlus :=
  fun j ↦ if j = i + 1 then a else if j = i + 2 then b else 0

@[simp]
theorem honestColVec_add_one {m : ℕ} (i : Fin (2 * m + 1)) (a b : MaxPlus) :
    honestColVec m i a b (i + 1) = a := by
  simp [honestColVec]

@[simp]
theorem honestColVec_add_two {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m + 1)) (a b : MaxPlus) :
    honestColVec m i a b (i + 2) = b := by
  have hne : i + 2 ≠ i + 1 := (fin_add_one_ne_add_two hm i).symm
  simp [honestColVec, hne]

theorem honestColVec_eq_zero {m : ℕ} {i j : Fin (2 * m + 1)} (a b : MaxPlus)
    (h1 : j ≠ i + 1) (h2 : j ≠ i + 2) :
    honestColVec m i a b j = 0 := by
  simp [honestColVec, h1, h2]

/-- Every column `j` of an honest matrix equals `honestColVec m j (A (j + 1) j) (A (j + 2) j)`. -/
theorem col_eq_honestColVec {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (j i : Fin (2 * m + 1)) :
    A i j = honestColVec m j (A (j + 1) j) (A (j + 2) j) i := by
  by_cases h1 : i = j + 1
  · subst h1
    simp [honestColVec]
  · by_cases h2 : i = j + 2
    · subst h2
      have hne : j + 2 ≠ j + 1 := h1
      simp [honestColVec, hne]
    · simp [honestColVec, h1, h2, hA.2.2 i j h1 h2]

/-- Number of finite (`≠ -∞`) entries of a vector over `MaxPlus`. -/
noncomputable def vecSupportCount {n : ℕ} (v : Fin n → MaxPlus) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun j ↦ v j ≠ 0).card

/-- Matrix support `supp(M)`, defined as the maximum over all columns `j` of the number of
finite (`≠ -∞`) entries in column `j`. -/
noncomputable def matSupport {n : ℕ} (M : Matrix (Fin n) (Fin n) MaxPlus) : ℕ :=
  Finset.univ.sup fun j ↦ vecSupportCount (fun i ↦ M i j)

theorem matSupport_def {n : ℕ} (M : Matrix (Fin n) (Fin n) MaxPlus) :
    matSupport M = Finset.univ.sup fun j ↦ vecSupportCount (fun i ↦ M i j) :=
  rfl

/-- Concrete `3 × 3` matrix from the running support example (`B` with entries `3, -∞, 4` on row 1,
`-∞, 1, -2` on row 2, and `-∞` on row 3). -/
noncomputable def exampleSupportMatrix : Matrix (Fin 3) (Fin 3) MaxPlus :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then maxPlusOfReal 3
    else if i = 0 ∧ j = 2 then maxPlusOfReal 4
    else if i = 1 ∧ j = 1 then maxPlusOfReal 1
    else if i = 1 ∧ j = 2 then maxPlusOfReal (-2)
    else 0

/-- The concrete `3 × 3` example matrix has support `2`. -/
theorem matSupport_exampleSupportMatrix : matSupport exampleSupportMatrix = 2 := by
  classical
  have hc0 : vecSupportCount (fun i ↦ exampleSupportMatrix i 0) = 1 := by
    have hset : (Finset.univ.filter fun i : Fin 3 ↦ exampleSupportMatrix i 0 ≠ 0) = {0} := by
      ext i
      fin_cases i <;> simp [exampleSupportMatrix]
    simp [vecSupportCount, hset]
  have hc1 : vecSupportCount (fun i ↦ exampleSupportMatrix i 1) = 1 := by
    have hset : (Finset.univ.filter fun i : Fin 3 ↦ exampleSupportMatrix i 1 ≠ 0) = {1} := by
      ext i
      fin_cases i <;> simp [exampleSupportMatrix]
    simp [vecSupportCount, hset]
  have hc2 : vecSupportCount (fun i ↦ exampleSupportMatrix i 2) = 2 := by
    have hset : (Finset.univ.filter fun i : Fin 3 ↦ exampleSupportMatrix i 2 ≠ 0) = {0, 1} := by
      ext i
      fin_cases i <;> simp [exampleSupportMatrix]
    simp [vecSupportCount, hset]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by
    ext x
    fin_cases x <;> simp
  rw [matSupport, huniv, Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton,
    hc0, hc1, hc2]
  decide

/-! ### Associated directed graph and tropical walk-weight bridge -/

/-- The directed graph `G(A)` on `Fin (2 * m + 1)` where `u` has outgoing edges to `u + 1` and
`u + 2`. -/
def honestDigraph (m : ℕ) : Digraph (Fin (2 * m + 1)) where
  Adj u v := v = u + 1 ∨ v = u + 2

@[simp, grind =]
theorem honestDigraph_adj {m : ℕ} (u v : Fin (2 * m + 1)) :
    (honestDigraph m).Adj u v ↔ v = u + 1 ∨ v = u + 2 :=
  Iff.rfl

/-- Tropical weight of a directed walk in `honestDigraph m` with respect to matrix `A`, given by
the tropical product (real sum) of `A v u` along all traversed edges `u → v`. -/
noncomputable def walkTropicalWeight {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t) : MaxPlus :=
  (p.arrows.map fun e ↦ A e.2.1 e.1).prod

@[simp]
theorem walkTropicalWeight_nil {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (s : Fin (2 * m + 1)) :
    walkTropicalWeight A (ArrowWalk.nil s : ArrowWalk (honestDigraph m).AdjHom s s) = 1 := by
  simp [walkTropicalWeight]

@[simp]
theorem walkTropicalWeight_cons {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s u v : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s u)
    (e : (honestDigraph m).AdjHom u v) :
    walkTropicalWeight A (ArrowWalk.cons p e) = walkTropicalWeight A p * A v u := by
  simp [walkTropicalWeight]

/-- Real-valued weight of a directed walk in `honestDigraph m` with respect to `A`. -/
noncomputable def walkRealWeight {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t) : ℝ :=
  (p.arrows.map fun e ↦ maxPlusToReal (A e.2.1 e.1)).sum

@[simp]
theorem walkRealWeight_nil {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (s : Fin (2 * m + 1)) :
    walkRealWeight A (ArrowWalk.nil s : ArrowWalk (honestDigraph m).AdjHom s s) = 0 := by
  simp [walkRealWeight]

@[simp]
theorem walkRealWeight_cons {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s u v : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s u)
    (e : (honestDigraph m).AdjHom u v) :
    walkRealWeight A (ArrowWalk.cons p e) = walkRealWeight A p + maxPlusToReal (A v u) := by
  simp [walkRealWeight]

theorem walkTropicalWeight_eq_ofReal {m : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t) :
    walkTropicalWeight A p = maxPlusOfReal (walkRealWeight A p) := by
  induction p using Quiver.Path.rec with
  | nil =>
    change walkTropicalWeight A (ArrowWalk.nil s : ArrowWalk (honestDigraph m).AdjHom s s) =
      maxPlusOfReal (walkRealWeight A (ArrowWalk.nil s : ArrowWalk (honestDigraph m).AdjHom s s))
    simp [maxPlusOfReal]
  | @cons u v p e ih =>
    change walkTropicalWeight A (ArrowWalk.cons p e) =
      maxPlusOfReal (walkRealWeight A (ArrowWalk.cons p e))
    rw [walkTropicalWeight_cons, walkRealWeight_cons, ih, maxPlusOfReal_add]
    congr 1
    rcases e.down with rfl | rfl
    · obtain ⟨r, _, hr⟩ := hA.1 u
      rw [hr, maxPlusToReal_ofReal]
    · obtain ⟨r, _, hr⟩ := hA.2.1 u
      rw [hr, maxPlusToReal_ofReal]

/-- Endpoint reached from `s : Fin (2 * m + 1)` by executing a sequence of `k` steps
`f : Fin k → Bool` (`false` = `+1`, `true` = `+2`). -/
def seqEndpoint {m k : ℕ} (s : Fin (2 * m + 1)) (f : Fin k → Bool) : Fin (2 * m + 1) :=
  s + ⟨(k + (Finset.univ.filter fun t ↦ f t = true).card) % (2 * m + 1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp]
theorem seqEndpoint_zero {m : ℕ} (s : Fin (2 * m + 1)) (f : Fin 0 → Bool) :
    seqEndpoint s f = s := by
  ext
  simp [seqEndpoint]

theorem seqEndpoint_snoc {m k : ℕ} (s : Fin (2 * m + 1)) (f : Fin k → Bool) (b : Bool) :
    seqEndpoint s (Fin.snoc (α := fun _ ↦ Bool) f b) =
      seqEndpoint s f + (if b then 2 else 1) := by
  have hcard : (Finset.univ.filter fun t : Fin (k + 1) ↦
      Fin.snoc (α := fun _ ↦ Bool) f b t = true).card =
      (Finset.univ.filter fun t : Fin k ↦ f t = true).card + (if b then 1 else 0) := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc (α := fun _ ↦ Bool) b f,
      Fin.snoc_last (α := fun _ ↦ Bool) b f]
  have h1 : ((1 : Fin (2 * m + 1)) : ℕ) = 1 % (2 * m + 1) := rfl
  have h2 : ((2 : Fin (2 * m + 1)) : ℕ) = 2 % (2 * m + 1) := rfl
  ext
  simp only [seqEndpoint, hcard, Fin.val_add]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, h1, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega
  · simp only [↓reduceIte, h2, Nat.add_mod_mod, Nat.mod_add_mod]
    congr 1
    omega

/-- Prefix restriction of a Boolean step sequence to its first `n ≤ k` steps. -/
def prefixBoolSeq {k : ℕ} (f : Fin k → Bool) (n : ℕ) (hn : n ≤ k) : Fin n → Bool :=
  fun j ↦ f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩

/-- Tropical weight of a `k`-step Boolean sequence starting at `s` with respect to `A`. -/
noncomputable def seqTropicalWeight {m k : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) : MaxPlus :=
  ∏ t : Fin k,
    let u := seqEndpoint s (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
    if f t then A (u + 2) u else A (u + 1) u

theorem seqTropicalWeight_zero {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus) (s : Fin (2 * m + 1))
    (f : Fin 0 → Bool) :
    seqTropicalWeight A s f = 1 := by
  simp [seqTropicalWeight]

theorem seqTropicalWeight_snoc {m k : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) (b : Bool) :
    seqTropicalWeight A s (Fin.snoc (α := fun _ ↦ Bool) f b) =
      seqTropicalWeight A s f *
        (if b then A (seqEndpoint s f + 2) (seqEndpoint s f)
         else A (seqEndpoint s f + 1) (seqEndpoint s f)) := by
  rw [seqTropicalWeight, Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlast : Fin.snoc (α := fun _ ↦ Bool) f b (Fin.last k) = b :=
    Fin.snoc_last (α := fun _ ↦ Bool) b f
  rw [hlast]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hcast : Fin.snoc (α := fun _ ↦ Bool) f b t.castSucc = f t :=
      Fin.snoc_castSucc (α := fun _ ↦ Bool) b f t
    have hsub : prefixBoolSeq (Fin.snoc (α := fun _ ↦ Bool) f b) t.val
        (Nat.le_of_lt t.castSucc.isLt) = prefixBoolSeq f t.val (Nat.le_of_lt t.isLt) := by
      ext j
      exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b f ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
    rw [hcast, hsub]
  · have hsub : prefixBoolSeq (Fin.snoc (α := fun _ ↦ Bool) f b) k (Nat.le_succ k) = f := by
      ext j
      exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b f j
    rw [hsub]

/-- Transport the target vertex of a walk in `honestDigraph m` along an equality of endpoints. -/
def castWalkTarget {m : ℕ} {s t₁ t₂ : Fin (2 * m + 1)} (ht : t₁ = t₂)
    (w : ArrowWalk (honestDigraph m).AdjHom s t₁) :
    ArrowWalk (honestDigraph m).AdjHom s t₂ :=
  ht ▸ w

@[simp]
theorem castWalkTarget_length {m : ℕ} {s t₁ t₂ : Fin (2 * m + 1)} (ht : t₁ = t₂)
    (w : ArrowWalk (honestDigraph m).AdjHom s t₁) :
    ArrowWalk.length (castWalkTarget ht w) = ArrowWalk.length w := by
  subst ht
  rfl

@[simp]
theorem walkTropicalWeight_castWalkTarget {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s t₁ t₂ : Fin (2 * m + 1)} (ht : t₁ = t₂)
    (w : ArrowWalk (honestDigraph m).AdjHom s t₁) :
    walkTropicalWeight A (castWalkTarget ht w) = walkTropicalWeight A w := by
  subst ht
  rfl

/-- Construct a directed walk of length `k` in `honestDigraph m` from a Boolean step sequence. -/
def boolSeqToWalk {m k : ℕ} (s : Fin (2 * m + 1)) :
    ∀ (f : Fin k → Bool), ArrowWalk (honestDigraph m).AdjHom s (seqEndpoint s f) :=
  match k with
  | 0 => fun f ↦
    castWalkTarget (seqEndpoint_zero s f).symm (ArrowWalk.nil s)
  | k + 1 => fun f ↦
    let f₀ : Fin k → Bool := Fin.init f
    let w₀ := boolSeqToWalk s f₀
    have hadj : (honestDigraph m).Adj (seqEndpoint s f₀)
        (seqEndpoint s f₀ + (if f (Fin.last k) then 2 else 1)) := by
      cases f (Fin.last k) <;> simp
    have ht : seqEndpoint s f₀ + (if f (Fin.last k) then 2 else 1) = seqEndpoint s f := by
      rw [← seqEndpoint_snoc, Fin.snoc_init_self]
    castWalkTarget ht (ArrowWalk.cons w₀ ⟨hadj⟩)

theorem boolSeqToWalk_length {m k : ℕ} (s : Fin (2 * m + 1)) (f : Fin k → Bool) :
    ArrowWalk.length (boolSeqToWalk s f) = k := by
  induction k with
  | zero =>
    simp only [boolSeqToWalk, castWalkTarget_length]
    rfl
  | succ k ih =>
    simp only [boolSeqToWalk, castWalkTarget_length]
    change ArrowWalk.length (boolSeqToWalk s (Fin.init f)) + 1 = k + 1
    rw [ih]

theorem walkTropicalWeight_boolSeqToWalk {m k : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) :
    walkTropicalWeight A (boolSeqToWalk s f) = seqTropicalWeight A s f := by
  induction k with
  | zero =>
    simp only [boolSeqToWalk, walkTropicalWeight_castWalkTarget, walkTropicalWeight_nil,
      seqTropicalWeight_zero]
  | succ k ih =>
    simp only [boolSeqToWalk, walkTropicalWeight_castWalkTarget, walkTropicalWeight_cons,
      ih (Fin.init f)]
    conv_rhs => rw [← Fin.snoc_init_self f, seqTropicalWeight_snoc]
    cases f (Fin.last k) <;> simp

/-- Extract the Boolean step sequence (`false` = `+1`, `true` = `+2`) from a directed walk in
`honestDigraph m`. -/
def walkToBoolSeq {m : ℕ} {s t : Fin (2 * m + 1)}
    (p : ArrowWalk (honestDigraph m).AdjHom s t) : Fin (ArrowWalk.length p) → Bool :=
  match p with
  | @Quiver.Path.nil _ .(_) _ => Fin.elim0
  | @Quiver.Path.cons _ .(_) _ u v p₀ _ =>
    Fin.snoc (walkToBoolSeq p₀) (decide (v = u + 2))

theorem seqEndpoint_walkToBoolSeq {m : ℕ} (hm : 2 ≤ m) {s t : Fin (2 * m + 1)}
    (p : ArrowWalk (honestDigraph m).AdjHom s t) :
    seqEndpoint s (walkToBoolSeq p) = t := by
  induction p using Quiver.Path.rec with
  | nil =>
    change seqEndpoint s Fin.elim0 = s
    simp
  | @cons u v p₀ e ih =>
    change seqEndpoint s (Fin.snoc (walkToBoolSeq p₀) (decide (v = u + 2))) = v
    rw [seqEndpoint_snoc, ih]
    rcases e.down with rfl | rfl
    · have hne : u + 1 ≠ u + 2 := fin_add_one_ne_add_two hm u
      simp [hne]
    · simp

theorem walkTropicalWeight_eq_seqTropicalWeight {m : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t) :
    walkTropicalWeight A p = seqTropicalWeight A s (walkToBoolSeq p) := by
  induction p using Quiver.Path.rec with
  | nil =>
    change walkTropicalWeight A (ArrowWalk.nil s : ArrowWalk (honestDigraph m).AdjHom s s) =
      seqTropicalWeight A s Fin.elim0
    simp [seqTropicalWeight_zero]
  | @cons u v p₀ e ih =>
    change walkTropicalWeight A (ArrowWalk.cons p₀ e) =
      seqTropicalWeight A s (Fin.snoc (walkToBoolSeq p₀) (decide (v = u + 2)))
    rw [walkTropicalWeight_cons, seqTropicalWeight_snoc, seqEndpoint_walkToBoolSeq hm p₀, ih]
    rcases e.down with rfl | rfl
    · have hne : u + 1 ≠ u + 2 := fin_add_one_ne_add_two hm u
      simp [hne]
    · simp

/-- Matrix entry `(A ^ k) i j` for an honest matrix `A` (`m ≥ 2`) equals the max-plus sum
(supremum) of `seqTropicalWeight A j f` over all `k`-step Boolean sequences `f : Fin k → Bool`
ending at `i`. -/
theorem pow_entry_eq_sum_seq {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A) :
    ∀ (k : ℕ) (i j : Fin (2 * m + 1)),
      (A ^ k) i j =
        ∑ f ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun f ↦ seqEndpoint j f = i),
          seqTropicalWeight A j f
  | 0, i, j => by
    by_cases hij : j = i
    · subst hij
      have hfilt :
          (Finset.univ.filter fun f : Fin 0 → Bool ↦ seqEndpoint j f = j) = {Fin.elim0} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, seqEndpoint_zero j _⟩,
           fun f _ ↦ Subsingleton.elim f Fin.elim0⟩
      rw [hfilt, Finset.sum_singleton, seqTropicalWeight_zero]
      simp
    · have hfilt :
          (Finset.univ.filter fun f : Fin 0 → Bool ↦ seqEndpoint j f = i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun f _ h ↦ hij (by simpa using h)
      rw [hfilt, Finset.sum_empty]
      simp [Ne.symm hij]
  | k + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    have ih := pow_entry_eq_sum_seq hm hA k
    have hsplit : ∀ l : Fin (2 * m + 1),
        A i l * (A ^ k) l j =
          ∑ f ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun f ↦ seqEndpoint j f = l),
            seqTropicalWeight A j f * A i l := by
      intro l
      rw [ih l j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    simp_rw [hsplit]
    have hpart :
        (∑ l : Fin (2 * m + 1),
          ∑ f ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun f ↦ seqEndpoint j f = l),
            seqTropicalWeight A j f * A i l) =
          ∑ f : Fin k → Bool, seqTropicalWeight A j f * A i (seqEndpoint j f) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Bool)) (seqEndpoint j)]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun f hf ↦ ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [hpart]
    have hbool :
        (∑ f : Fin k → Bool, seqTropicalWeight A j f * A i (seqEndpoint j f)) =
          ∑ f : Fin k → Bool,
            ((if seqEndpoint j f + 1 = i then
                seqTropicalWeight A j f * A (seqEndpoint j f + 1) (seqEndpoint j f) else 0) +
             (if seqEndpoint j f + 2 = i then
                seqTropicalWeight A j f * A (seqEndpoint j f + 2) (seqEndpoint j f) else 0)) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases h1 : seqEndpoint j f + 1 = i
      · subst h1
        have hne : seqEndpoint j f + 2 ≠ seqEndpoint j f + 1 :=
          (fin_add_one_ne_add_two hm (seqEndpoint j f)).symm
        simp [hne]
      · by_cases h2 : seqEndpoint j f + 2 = i
        · subst h2
          simp [h1]
        · have hzero : A i (seqEndpoint j f) = 0 :=
            hA.2.2 i (seqEndpoint j f) (Ne.symm h1) (Ne.symm h2)
          simp [h1, h2, hzero]
    rw [hbool]
    symm
    rw [Finset.sum_filter]
    let hsnocEquiv : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun g ↦ (Fin.init g, g (Fin.last k))
        left_inv := fun p ↦ by ext <;> simp
        right_inv := Fin.snoc_init_self }
    rw [← Fintype.sum_equiv hsnocEquiv
      (fun p : (Fin k → Bool) × Bool ↦
        if seqEndpoint j (Fin.snoc p.1 p.2) = i then
          seqTropicalWeight A j (Fin.snoc p.1 p.2) else 0)
      (fun g : Fin (k + 1) → Bool ↦
        if seqEndpoint j g = i then seqTropicalWeight A j g else 0)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, seqEndpoint_snoc, seqTropicalWeight_snoc,
      Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_congr rfl fun f _ ↦ add_comm _ _

/-- An entry `(A ^ k) i j` of an honest matrix `A` (`m ≥ 2`) is finite (`≠ 0`) if and only if
there exists a `k`-step sequence (equivalently a directed walk of length `k`) from `j` to `i`. -/
theorem pow_entry_ne_zero_iff_exists_seq {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (i j : Fin (2 * m + 1)) :
    (A ^ k) i j ≠ 0 ↔ ∃ f : Fin k → Bool, seqEndpoint j f = i := by
  rw [pow_entry_eq_sum_seq hm hA k i j]
  have hwt_ne : ∀ f : Fin k → Bool, seqTropicalWeight A j f ≠ 0 := by
    intro f
    rw [seqTropicalWeight, Finset.prod_ne_zero_iff]
    intro t _
    cases hft : f t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, _, hr⟩ := hA.1 (seqEndpoint j (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt)))
      rw [hr]
      exact maxPlusOfReal_ne_zero r
    · simp only [↓reduceIte]
      obtain ⟨r, _, hr⟩ := hA.2.1 (seqEndpoint j (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt)))
      rw [hr]
      exact maxPlusOfReal_ne_zero r
  constructor
  · intro hsum
    by_contra! hno
    have hempty :
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun f ↦ seqEndpoint j f = i)) = ∅ := by
      ext f
      simp [hno f]
    rw [hempty, Finset.sum_empty] at hsum
    exact hsum rfl
  · rintro ⟨f, hf⟩ hsum
    have hmem : f ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun g ↦ seqEndpoint j g = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
    have hle : seqTropicalWeight A j f ≤
        ∑ g ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun g ↦ seqEndpoint j g = i),
          seqTropicalWeight A j g := by
      have hsplit := Finset.add_sum_erase
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun g ↦ seqEndpoint j g = i))
        (seqTropicalWeight A j) hmem
      rw [← hsplit]
      exact le_add_of_nonneg_right bot_le
    rw [hsum] at hle
    exact hwt_ne f (le_antisymm hle bot_le)

/-- Directed-walk characterization: `(A ^ k) i j ≠ 0` if and only if `honestDigraph m` has a
directed walk of length `k` from `j` to `i`. -/
theorem pow_entry_ne_zero_iff_exists_walk {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (i j : Fin (2 * m + 1)) :
    (A ^ k) i j ≠ 0 ↔
      ∃ p : ArrowWalk (honestDigraph m).AdjHom j i, ArrowWalk.length p = k := by
  rw [pow_entry_ne_zero_iff_exists_seq hm hA k i j]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨boolSeqToWalk j f, boolSeqToWalk_length j f⟩
  · rintro ⟨p, rfl⟩
    exact ⟨walkToBoolSeq p, seqEndpoint_walkToBoolSeq hm p⟩

/-- Step-count characterization: `(A ^ k) i j ≠ 0` if and only if there exists `c ≤ k` such that
`i = j + (k + c)` in `Fin (2 * m + 1)`. -/
theorem pow_entry_ne_zero_iff_exists_count {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (k : ℕ) (i j : Fin (2 * m + 1)) :
    (A ^ k) i j ≠ 0 ↔
      ∃ c ≤ k, i = j + ⟨(k + c) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  rw [pow_entry_ne_zero_iff_exists_seq hm hA k i j]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨(Finset.univ.filter fun t ↦ f t = true).card, ?_, rfl⟩
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun t : Fin k ↦ decide (t.val < c), ?_⟩
    have hcard : (Finset.univ.filter fun t : Fin k ↦ decide (t.val < c) = true).card = c := by
      have hbij : (Finset.univ.filter fun t : Fin k ↦ decide (t.val < c) = true) =
          (Finset.univ : Finset (Fin c)).map
            ⟨Fin.castLE hc, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_map]
        constructor
        · intro ht
          exact ⟨⟨t.val, ht⟩, rfl⟩
        · rintro ⟨a, rfl⟩
          exact a.isLt
      rw [hbij, Finset.card_map, Finset.card_fin]
    simp only [seqEndpoint, hcard]

/-- Real-valued weight of a `k`-step Boolean sequence starting at `s` with respect to `A`. -/
noncomputable def seqRealWeight {m k : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) : ℝ :=
  ∑ t : Fin k,
    let u := seqEndpoint s (prefixBoolSeq f t.val (Nat.le_of_lt t.isLt))
    if f t then maxPlusToReal (A (u + 2) u) else maxPlusToReal (A (u + 1) u)

@[simp]
theorem walkRealWeight_castWalkTarget {m : ℕ}
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus)
    {s t₁ t₂ : Fin (2 * m + 1)} (ht : t₁ = t₂)
    (w : ArrowWalk (honestDigraph m).AdjHom s t₁) :
    walkRealWeight A (castWalkTarget ht w) = walkRealWeight A w := by
  subst ht
  rfl

theorem seqTropicalWeight_eq_ofReal {m k : ℕ}
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    (s : Fin (2 * m + 1)) (f : Fin k → Bool) :
    seqTropicalWeight A s f = maxPlusOfReal (seqRealWeight A s f) := by
  rw [← walkTropicalWeight_boolSeqToWalk, walkTropicalWeight_eq_ofReal hA]
  congr 1
  induction k with
  | zero =>
    simp only [boolSeqToWalk, walkRealWeight_castWalkTarget, walkRealWeight_nil,
      seqRealWeight, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    simp only [boolSeqToWalk, walkRealWeight_castWalkTarget, walkRealWeight_cons,
      ih (Fin.init f)]
    conv_rhs => rw [← Fin.snoc_init_self f, seqRealWeight, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last,
      Fin.snoc_last (α := fun _ ↦ Bool) (f (Fin.last k)) (Fin.init f)]
    congr 1
    · rw [seqRealWeight]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 : Fin.snoc (α := fun _ ↦ Bool) (Fin.init f) (f (Fin.last k)) t.castSucc =
          Fin.init f t :=
        Fin.snoc_castSucc (α := fun _ ↦ Bool) (f (Fin.last k)) (Fin.init f) t
      have h2 : prefixBoolSeq
          (Fin.snoc (α := fun _ ↦ Bool) (Fin.init f) (f (Fin.last k))) t.val
            (Nat.le_of_lt t.castSucc.isLt) =
          prefixBoolSeq (Fin.init f) t.val (Nat.le_of_lt t.isLt) := by
        ext j
        exact Fin.snoc_castSucc (α := fun _ ↦ Bool) (f (Fin.last k)) (Fin.init f)
          ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
      rw [h1, h2]
    · have hsub : prefixBoolSeq
          (Fin.snoc (α := fun _ ↦ Bool) (Fin.init f) (f (Fin.last k))) k (Nat.le_succ k) =
          Fin.init f := by
        ext j
        exact Fin.snoc_castSucc (α := fun _ ↦ Bool) (f (Fin.last k)) (Fin.init f) j
      rw [hsub]
      cases f (Fin.last k) <;> simp

theorem walkRealWeight_eq_seqRealWeight {m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) MaxPlus} (hA : IsHonestMatrix A)
    {s t : Fin (2 * m + 1)} (p : ArrowWalk (honestDigraph m).AdjHom s t) :
    walkRealWeight A p = seqRealWeight A s (walkToBoolSeq p) := by
  rw [← maxPlusOfReal_inj, ← walkTropicalWeight_eq_ofReal hA p,
    ← seqTropicalWeight_eq_ofReal hA s (walkToBoolSeq p),
    walkTropicalWeight_eq_seqTropicalWeight hm A p]

/-- A max-plus square matrix `A` is `p`-perfect (`p > 1`) if `p` is the smallest integer `> 1`
such that every entry of `A ^ p` is finite (`≠ 0`). -/
def IsPerfect {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) (p : ℕ) : Prop :=
  1 < p ∧ (∀ i j : Fin n, (A ^ p) i j ≠ 0) ∧
    ∀ q : ℕ, 1 < q → q < p → ¬ (∀ i j : Fin n, (A ^ q) i j ≠ 0)

theorem isPerfect_def {n : ℕ} (A : Matrix (Fin n) (Fin n) MaxPlus) (p : ℕ) :
    IsPerfect A p ↔
      1 < p ∧ (∀ i j : Fin n, (A ^ p) i j ≠ 0) ∧
        ∀ q : ℕ, 1 < q → q < p → ¬ (∀ i j : Fin n, (A ^ q) i j ≠ 0) :=
  Iff.rfl

end Papers.arxiv_2407_10682
