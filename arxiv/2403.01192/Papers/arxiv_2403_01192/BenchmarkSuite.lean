module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.NonseparableBasisFunctions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BMS Benchmark Suite `f₁`–`f₁₅` (`arXiv:2403.01192v2`, Section IV.A, Table II)

Formalization of the 15 Benchmark based on Multiple Separability (BMS) test functions
`bmsF1`–`bmsF15` and regularized `bmsF15Shifted` from Section IV.A, Table II
of Tian, Chen, Du, Tang, Jin, and Yen, *"A Composite Decomposition Method for Large-Scale Global
Optimization"* (`arXiv:2403.01192v2`):
1. **Benchmark slice arithmetic and definitions**: `bmsBlock_le_quarter`, `bmsBlock_le_D`,
   `bms_slice_lengths_exact`, `bmsF1`–`bmsF9` (fully separable), `bmsF10` (`bmsF10OptVec`),
   `bmsF11`–`bmsF15` (partially separable), and regularized `bmsF15Shifted`, with `_def` and
   `@[simp, grind =]` `_apply` API lemmas.
2. **Global minima, uniqueness, and `bmsF15` unboundedness below**:
   - Exact global minimum bounds and unique minimizer equivalences `bmsF1_ge_one`–`bmsF14_ge_one`
     and `bmsF15Shifted_ge_one`, plus strict positivity of the inner `bmsF15` Schwefel sum off the
     shift center (`bmsF15_inner_pos_of_ne`).
   - Genuine unboundedness below of literal `bmsF15` near `o` (`bmsF15_unbounded_below_near_opt`):
     whenever `1 ≤ (D / 4) / m`, `1 ≤ m`, `o ∈ boxDomain lb ub`, and `o (P ⟨0, _⟩) < ub (P ⟨0, _⟩)`,
     for every `B : ℝ` there exists `x ∈ boxDomain lb ub` where the inner Schwefel sum is strictly
     positive (genuine logarithm domain `(0, ∞)`) and `bmsF15 m P o x < B`.
3. **Coordinate and partial argmin separability**:
   - Full coordinate separability (`isCoordSeparableOn_bmsF1`–`isCoordSeparableOn_bmsF9`, plus
     `isFullySeparableOn_bmsF1`–`isFullySeparableOn_bmsF9` on `boxDomain`).
   - Partial group-plus-coordinate argmin separability (`isArgminSeparableOn_bmsF10`–`bmsF14`,
     `isArgminSeparableOn_bmsF15Shifted`, and `isArgminSeparableOn_bmsF15_pos`).

## Main declarations

- `Papers.arxiv_2403_01192.bmsBlock_le_quarter`, `bmsBlock_le_D`, `bms_slice_lengths_exact`.
- `Papers.arxiv_2403_01192.bmsF1`–`bmsF15`, `bmsF10OptVec`, `bmsF15Shifted`.
- `Papers.arxiv_2403_01192.bmsF1_ge_one`–`bmsF14_ge_one`, `bmsF15Shifted_ge_one`,
  `bmsF15_inner_pos_of_ne`, `bmsF15_unbounded_below_near_opt`.
- `Papers.arxiv_2403_01192.isCoordSeparableOn_bmsF1`–`isCoordSeparableOn_bmsF9`,
  `isFullySeparableOn_bmsF1`–`isFullySeparableOn_bmsF9`,
  `isArgminSeparableOn_bmsF10`–`isArgminSeparableOn_bmsF14`,
  `isArgminSeparableOn_bmsF15Shifted`, `isArgminSeparableOn_bmsF15_pos`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v2`, Section IV.A,
Table II `\label{tab BMS}`, lines 887–964):
- `bmsF1`–`bmsF6` (`f₁`–`f₆`, lines 896–901); `bmsF7`–`bmsF9` (`f₇`–`f₉`, lines 903–905);
  `bmsF10`–`bmsF15` (`f₁₀`–`f₁₅`, lines 907–912); slice dimensions `D ∈ {1000, …, 5000}`, `m = 50`
  (lines 943–955): `bms_slice_lengths_exact`.

## Formalization Notes

**Table II `f₁₅` logarithm argument (`\label{tab BMS}`, line 912)**: literal `f₁₅` takes
`log (∑ k, F_schw(...))`, whose inner sum vanishes at `x = o` and diverges to `-∞` as `x → o`
inside any box allowing perturbation of coordinate `P 0` (`bmsF15_unbounded_below_near_opt`). Thus
`bmsF15` is argmin-separable on boxes with `0 < ∑ k, ...` (`isArgminSeparableOn_bmsF15_pos`), while
`bmsF15Shifted` (`log (1 + ∑ ...)`) restores a unique global minimum `1` at `x = o`.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Benchmark Slice Arithmetic and Test Function Definitions -/

section Definitions

/-- Every block index `k : Fin ((D / 4) / m)` satisfies `k.1 * m + m ≤ D / 4`. -/
theorem bmsBlock_le_quarter {D m : ℕ} (k : Fin ((D / 4) / m)) : k.1 * m + m ≤ D / 4 := by
  have hkm : k.1 * m + m ≤ ((D / 4) / m) * m := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right m k.isLt
  exact le_trans hkm (Nat.div_mul_le_self (D / 4) m)

/-- Every block index `k : Fin ((D / 4) / m)` satisfies `k.1 * m + m ≤ D`. -/
theorem bmsBlock_le_D {D m : ℕ} (k : Fin ((D / 4) / m)) : k.1 * m + m ≤ D :=
  le_trans (bmsBlock_le_quarter k) (by omega)

/-- Exactness of integer-division slice lengths on the benchmark dimensions: when `10 ∣ D`
(`f₁`–`f₉`), `D / 2 + (D - D / 2) = D`, `4 * (D / 10) = 2 * (D / 5)`, and
`6 * (D / 10) = 3 * (D / 5)`; when `4 * m ∣ D` (`f₁₀`–`f₁₅`), `D - 3 * (D / 4) = D / 4` and
`((D / 4) / m) * m = D / 4`. -/
theorem bms_slice_lengths_exact {D m : ℕ} :
    (10 ∣ D → D / 2 + (D - D / 2) = D ∧ 4 * (D / 10) = 2 * (D / 5) ∧
      6 * (D / 10) = 3 * (D / 5)) ∧
    (4 * m ∣ D → D - 3 * (D / 4) = D / 4 ∧ ((D / 4) / m) * m = D / 4) := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨by omega, ?_, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨?_, ?_⟩⟩
  · subst hq; rw [show 10 * q = 5 * (2 * q) by ring, Nat.mul_div_right _ (by norm_num),
      show 5 * (2 * q) = 10 * q by ring, Nat.mul_div_right _ (by norm_num)]; ring
  · subst hq; rw [show 10 * q = 5 * (2 * q) by ring, Nat.mul_div_right _ (by norm_num),
      show 5 * (2 * q) = 10 * q by ring, Nat.mul_div_right _ (by norm_num)]; ring
  · subst hq; rw [show 4 * m * q = 4 * (m * q) by ring, Nat.mul_div_right _ (by norm_num)]; omega
  · subst hq; rw [show 4 * m * q = 4 * (m * q) by ring, Nat.mul_div_right _ (by norm_num)]
    exact Nat.div_mul_cancel (dvd_mul_right m q)

/-- BMS `f₁` (Table II): `F_rast(z(P₁:P_{D/2})) + F_prodras(z(P_{D/2+1}:P_D))`. -/
noncomputable def bmsF1 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisProdRastrigin (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF1_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF1 P o = fun x ↦ basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisProdRastrigin (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF1_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF1 P o x = basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisProdRastrigin (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₂` (Table II): `F_sphe(z(P₁:P_{D/2})) + F_prodsqu(z(P_{D/2+1}:P_D))`. -/
def bmsF2 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF2_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF2 P o = fun x ↦ basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisProdSq (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF2_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF2 P o x = basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisProdSq (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₃` (Table II): `F_rast(z(P₁:P_{D/2})) + F_logabs(z(P_{D/2+1}:P_D))`. -/
noncomputable def bmsF3 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF3_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF3 P o = fun x ↦ basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF3_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF3 P o x = basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₄` (Table II): `F_sphe(z(P₁:P_{D/2})) + F_cone(z(P_{D/2+1}:P_D))`. -/
noncomputable def bmsF4 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF4_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF4 P o = fun x ↦ basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF4_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF4 P o x = basisSphere (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₅` (Table II): `F_prodsqu(z(P₁:P_{D/2})) + F_logabs(z(P_{D/2+1}:P_D))`. -/
noncomputable def bmsF5 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisProdSq (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF5_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF5 P o = fun x ↦ basisProdSq (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF5_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF5 P o x = basisProdSq (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisLogAbs (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₆` (Table II): `F_prodras(z(P₁:P_{D/2})) + F_cone(z(P_{D/2+1}:P_D))`. -/
noncomputable def bmsF6 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisProdRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
    basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
theorem bmsF6_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF6 P o = fun x ↦
      basisProdRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
        basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl
@[simp, grind =] theorem bmsF6_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF6 P o x = basisProdRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      basisCone (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega)) := by rfl

/-- BMS `f₇` (Table II, `10 ∣ D`): three-type fully separable
`(P₁:P_{D/5*2}, P_{D/5*2+1}:P_{D/10*7}, P_{D/10*7+1}:P_D)` slices (`10 ∣ D` aligns `(2/5, 3/10,
3/10)` proportions). -/
noncomputable def bmsF7 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (2 * (D / 5)) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 5))
      (7 * (D / 10) - 2 * (D / 5)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega))
theorem bmsF7_def {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF7 h10 P o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (2 * (D / 5)) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 5))
          (7 * (D / 10) - 2 * (D / 5)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
        basisLogAbs
          (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega)) := by rfl
@[simp, grind =] theorem bmsF7_apply {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D))
    (o x : Fin D → ℝ) : bmsF7 h10 P o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) 0 (2 * (D / 5)) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 5))
          (7 * (D / 10) - 2 * (D / 5)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
        basisLogAbs
          (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega)) := by rfl

/-- BMS `f₈` (Table II): three-type fully separable `(3/10, 2/5, 3/10)` slices. -/
noncomputable def bmsF8 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisElliptic (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
    basisProdRastrigin (vecSlice (shiftedPermVec P o x) (3 * (D / 10)) (4 * (D / 10)) (by omega)) +
    basisCone (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega))
theorem bmsF8_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF8 P o = fun x ↦
      basisElliptic (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
        basisProdRastrigin
          (vecSlice (shiftedPermVec P o x) (3 * (D / 10)) (4 * (D / 10)) (by omega)) +
        basisCone
          (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega)) := by rfl
@[simp, grind =] theorem bmsF8_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF8 P o x =
      basisElliptic (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
        basisProdRastrigin
          (vecSlice (shiftedPermVec P o x) (3 * (D / 10)) (4 * (D / 10)) (by omega)) +
        basisCone
          (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega)) := by rfl

/-- BMS `f₉` (Table II, `10 ∣ D`): three-type fully separable
`(P₁:P_{D/10*3}, P_{D/10*3+1}:P_{D/5*3}, P_{D/5*3+1}:P_D)` slices (`10 ∣ D` aligns `3/10, 3/10,
2/5`). -/
noncomputable def bmsF9 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisSphere (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
    basisProdRastrigin (vecSlice (shiftedPermVec P o x) (3 * (D / 10))
      (3 * (D / 5) - 3 * (D / 10)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 5)) (D - 3 * (D / 5)) (by omega))
theorem bmsF9_def {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF9 h10 P o = fun x ↦
      basisSphere (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (3 * (D / 10))
          (3 * (D / 5) - 3 * (D / 10)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
        basisLogAbs
          (vecSlice (shiftedPermVec P o x) (3 * (D / 5)) (D - 3 * (D / 5)) (by omega)) := by rfl
@[simp, grind =] theorem bmsF9_apply {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D))
    (o x : Fin D → ℝ) : bmsF9 h10 P o x =
      basisSphere (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (3 * (D / 10))
          (3 * (D / 5) - 3 * (D / 10)) (by rcases h10 with ⟨q, rfl⟩; omega)) +
        basisLogAbs
          (vecSlice (shiftedPermVec P o x) (3 * (D / 5)) (D - 3 * (D / 5)) (by omega)) := by rfl

/-- BMS `f₁₀` (Table II, line 952): one Rosenbrock group of size `D/4` + three separable quarters.
-/
noncomputable def bmsF10 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    basisRosenbrock (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))
theorem bmsF10_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF10 P o = fun x ↦
      basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        basisRosenbrock (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) := by rfl
@[simp, grind =] theorem bmsF10_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF10 P o x =
      basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        basisRosenbrock (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) := by rfl

/-- Exact global minimizer of `bmsF10 P o`: shifted by `1` on the Rosenbrock quarter. -/
def bmsF10OptVec {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) : Fin D → ℝ :=
  fun i ↦ o i + if (P.symm i).1 < D / 4 then 1 else 0
theorem bmsF10OptVec_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF10OptVec P o = fun i ↦ o i + if (P.symm i).1 < D / 4 then 1 else 0 := by rfl
@[simp, grind =] theorem bmsF10OptVec_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    (i : Fin D) : bmsF10OptVec P o i = o i + if (P.symm i).1 < D / 4 then 1 else 0 := by rfl

/-- BMS `f₁₁` (Table II, line 952): one Schwefel 1.2 group of size `D/4` + three separable quarters.
-/
noncomputable def bmsF11 {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    basisSchwefel12 (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))
theorem bmsF11_def {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF11 P o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        basisSchwefel12 (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) := by rfl
@[simp, grind =] theorem bmsF11_apply {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF11 P o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        basisSchwefel12 (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) := by rfl

/-- BMS `f₁₂` (Table II): `(D/4)/m` rotated Rastrigin blocks + three separable quarters. -/
noncomputable def bmsF12 {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    ∑ k : Fin ((D / 4) / m),
      basisRotRastrigin (R k) (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))
theorem bmsF12_def {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o : Fin D → ℝ) :
    bmsF12 m P R o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        ∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
          (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) := by rfl
@[simp, grind =] theorem bmsF12_apply {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) :
    bmsF12 m P R o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        ∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
          (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) := by rfl

/-- BMS `f₁₃` (Table II): `(D/4)/m` Schwefel 1.2 blocks + three separable quarters. -/
noncomputable def bmsF13 {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))
theorem bmsF13_def {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF13 m P o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        ∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) := by rfl
@[simp, grind =] theorem bmsF13_apply {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF13 m P o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        ∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) := by rfl

/-- BMS `f₁₄` (Table II): `√(∑ k, F_{rot_rast}(...))` + three separable quarters. -/
noncomputable def bmsF14 {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) : ℝ :=
  basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    Real.sqrt (∑ k : Fin ((D / 4) / m),
      basisRotRastrigin (R k) (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
theorem bmsF14_def {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o : Fin D → ℝ) :
    bmsF14 m P R o = fun x ↦
      basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.sqrt (∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
          (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl
@[simp, grind =] theorem bmsF14_apply {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) :
    bmsF14 m P R o x =
      basisSphere (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdRastrigin (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisCone (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.sqrt (∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
          (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl

/-- BMS `f₁₅` (Table II, line 912): literal `Real.log (∑ k, F_schw(...))` + three quarters. -/
noncomputable def bmsF15 {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    Real.log (∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
theorem bmsF15_def {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF15 m P o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.log (∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl
@[simp, grind =] theorem bmsF15_apply {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    bmsF15 m P o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.log (∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl

/-- Regularized BMS `f₁₅` replacing `log (∑ ...)` with `log (1 + ∑ ...)` so `x = o` is minimum. -/
noncomputable def bmsF15Shifted {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) : ℝ :=
  basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
    basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
    basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
    Real.log (1 + ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
theorem bmsF15Shifted_def {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ) :
    bmsF15Shifted m P o = fun x ↦
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.log (1 + ∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl
@[simp, grind =] theorem bmsF15Shifted_apply {D : ℕ} (m : ℕ) (P : Equiv.Perm (Fin D))
    (o x : Fin D → ℝ) : bmsF15Shifted m P o x =
      basisRastrigin (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        basisLogAbs (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        Real.log (1 + ∑ k : Fin ((D / 4) / m),
          basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) := by rfl

end Definitions

/-! ### 2. Global Minima, Uniqueness, and Unboundedness of `bmsF15` -/

section GlobalMinima

private lemma add_ge_one_and_eq_of_0_1 {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    1 ≤ a + b ∧ (a + b = 1 → a = 0 ∧ b = 1) :=
  ⟨by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma add_ge_zero_and_eq_of_0_0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + b ∧ (a + b = 0 → a = 0 ∧ b = 0) :=
  ⟨by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma add_ge_one_and_eq_of_1_0 {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    1 ≤ a + b ∧ (a + b = 1 → a = 1 ∧ b = 0) :=
  ⟨by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma add3_ge_one_and_eq_of_0_1_0 {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    1 ≤ a + b + c ∧ (a + b + c = 1 → a = 0 ∧ b = 1 ∧ c = 0) :=
  ⟨by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

private lemma add4_ge_one_and_eq_of_0_1_0_0 {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    1 ≤ a + b + c + d ∧ (a + b + c + d = 1 → a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) :=
  ⟨by linarith, fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Global minimum bound and unique minimizer `x = o` for `bmsF1`. -/
theorem bmsF1_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF1 P o x ∧ bmsF1 P o o = 1 ∧ (bmsF1 P o x = 1 ↔ x = o) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 :=
    one_le_basisProdRastrigin (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_one_and_eq_of_0_1 h1 h2
  refine ⟨by rw [bmsF1_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF1_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisRastrigin_eq_zero_iff _).mp ha) ((basisProdRastrigin_eq_one_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF2`. -/
theorem bmsF2_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF2 P o x ∧ bmsF2 P o o = 1 ∧ (bmsF2 P o x = 1 ↔ x = o) := by
  have h1 := basisSphere_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_one_and_eq_of_0_1 h1 h2
  refine ⟨by rw [bmsF2_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF2_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisSphere_eq_zero_iff _).mp ha) ((basisProdSq_eq_one_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF3`. -/
theorem bmsF3_ge_zero {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    0 ≤ bmsF3 P o x ∧ bmsF3 P o o = 0 ∧ (bmsF3 P o x = 0 ↔ x = o) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 := basisLogAbs_nonneg (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_zero_and_eq_of_0_0 h1 h2
  refine ⟨by rw [bmsF3_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF3_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisRastrigin_eq_zero_iff _).mp ha) ((basisLogAbs_eq_zero_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF4`. -/
theorem bmsF4_ge_zero {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    0 ≤ bmsF4 P o x ∧ bmsF4 P o o = 0 ∧ (bmsF4 P o x = 0 ↔ x = o) := by
  have h1 := basisSphere_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 := basisCone_nonneg (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_zero_and_eq_of_0_0 h1 h2
  refine ⟨by rw [bmsF4_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF4_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisSphere_eq_zero_iff _).mp ha) ((basisCone_eq_zero_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF5`. -/
theorem bmsF5_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF5 P o x ∧ bmsF5 P o o = 1 ∧ (bmsF5 P o x = 1 ↔ x = o) := by
  have h1 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 := basisLogAbs_nonneg (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_one_and_eq_of_1_0 h1 h2
  refine ⟨by rw [bmsF5_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF5_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisProdSq_eq_one_iff _).mp ha) ((basisLogAbs_eq_zero_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF6`. -/
theorem bmsF6_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF6 P o x ∧ bmsF6 P o o = 1 ∧ (bmsF6 P o x = 1 ↔ x = o) := by
  have h1 := one_le_basisProdRastrigin (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega))
  have h2 := basisCone_nonneg (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))
  have h := add_ge_one_and_eq_of_1_0 h1 h2
  refine ⟨by rw [bmsF6_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF6_apply] at heq; obtain ⟨ha, hb⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_two
    ((basisProdRastrigin_eq_one_iff _).mp ha) ((basisCone_eq_zero_iff _).mp hb)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF7`. -/
theorem bmsF7_ge_one {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF7 h10 P o x ∧ bmsF7 h10 P o o = 1 ∧ (bmsF7 h10 P o x = 1 ↔ x = o) := by
  have hord : 2 * (D / 5) ≤ 7 * (D / 10) := by rcases h10 with ⟨q, rfl⟩; omega
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) 0 (2 * (D / 5)) (by omega))
  have h2 := one_le_basisProdSq
    (vecSlice (shiftedPermVec P o x) (2 * (D / 5)) (7 * (D / 10) - 2 * (D / 5)) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega))
  have h := add3_ge_one_and_eq_of_0_1_0 h1 h2 h3
  refine ⟨by rw [bmsF7_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF7_apply] at heq; obtain ⟨ha, hb, hc⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_three (o₁ := 0) (l₁ := 2 * (D / 5))
    (o₂ := 2 * (D / 5)) (l₂ := 7 * (D / 10) - 2 * (D / 5))
    (o₃ := 7 * (D / 10)) (l₃ := D - 7 * (D / 10))
    (by omega) (by omega) (by omega) rfl rfl (by omega) (by omega)
    ((basisRastrigin_eq_zero_iff _).mp ha)
    ((basisProdSq_eq_one_iff _).mp hb) ((basisLogAbs_eq_zero_iff _).mp hc)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF8`. -/
theorem bmsF8_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF8 P o x ∧ bmsF8 P o o = 1 ∧ (bmsF8 P o x = 1 ↔ x = o) := by
  have h1 := basisElliptic_nonneg (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega))
  have h2 := one_le_basisProdRastrigin
    (vecSlice (shiftedPermVec P o x) (3 * (D / 10)) (4 * (D / 10)) (by omega))
  have h3 := basisCone_nonneg
    (vecSlice (shiftedPermVec P o x) (7 * (D / 10)) (D - 7 * (D / 10)) (by omega))
  have h := add3_ge_one_and_eq_of_0_1_0 h1 h2 h3
  refine ⟨by rw [bmsF8_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF8_apply] at heq; obtain ⟨ha, hb, hc⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_three (o₁ := 0) (l₁ := 3 * (D / 10))
    (o₂ := 3 * (D / 10)) (l₂ := 4 * (D / 10)) (o₃ := 7 * (D / 10)) (l₃ := D - 7 * (D / 10))
    (by omega) (by omega) (by omega) rfl rfl (by omega) (by omega)
    ((basisElliptic_eq_zero_iff _).mp ha)
    ((basisProdRastrigin_eq_one_iff _).mp hb)
    ((basisCone_eq_zero_iff _).mp hc)

/-- Global minimum bound and unique minimizer `x = o` for `bmsF9`. -/
theorem bmsF9_ge_one {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF9 h10 P o x ∧ bmsF9 h10 P o o = 1 ∧ (bmsF9 h10 P o x = 1 ↔ x = o) := by
  have hord : 3 * (D / 10) ≤ 3 * (D / 5) := by rcases h10 with ⟨q, rfl⟩; omega
  have h1 := basisSphere_nonneg (vecSlice (shiftedPermVec P o x) 0 (3 * (D / 10)) (by omega))
  have h2 := one_le_basisProdRastrigin
    (vecSlice (shiftedPermVec P o x) (3 * (D / 10)) (3 * (D / 5) - 3 * (D / 10)) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 5)) (D - 3 * (D / 5)) (by omega))
  have h := add3_ge_one_and_eq_of_0_1_0 h1 h2 h3
  refine ⟨by rw [bmsF9_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF9_apply] at heq; obtain ⟨ha, hb, hc⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_three (o₁ := 0) (l₁ := 3 * (D / 10))
    (o₂ := 3 * (D / 10)) (l₂ := 3 * (D / 5) - 3 * (D / 10))
    (o₃ := 3 * (D / 5)) (l₃ := D - 3 * (D / 5))
    (by omega) (by omega) (by omega) rfl rfl (by omega) (by omega)
    ((basisSphere_eq_zero_iff _).mp ha)
    ((basisProdRastrigin_eq_one_iff _).mp hb) ((basisLogAbs_eq_zero_iff _).mp hc)

/-- Global minimum bound `1` and unique minimizer `bmsF10OptVec P o` (`8 ≤ D`) for `bmsF10`. -/
theorem bmsF10_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF10 P o x ∧ bmsF10 P o (bmsF10OptVec P o) = 1 ∧
      (8 ≤ D → (bmsF10 P o x = 1 ↔ x = bmsF10OptVec P o)) := by
  have h1 := basisSphere_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdRastrigin
    (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisCone_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have h4 := basisRosenbrock_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))
  have hopt : bmsF10 P o (bmsF10OptVec P o) = 1 := by
    have hs1 : vecSlice (shiftedPermVec P o (bmsF10OptVec P o)) (D / 4) (D / 4) (by omega) = 0 := by
      ext j; simp only [vecSlice_apply, shiftedPermVec_apply, Pi.zero_apply, sub_eq_zero,
        bmsF10OptVec_apply, Equiv.symm_apply_apply]; simp [show ¬ (D / 4 + j.1 < D / 4) by omega]
    have hs2 : vecSlice (shiftedPermVec P o (bmsF10OptVec P o)) (2 * (D / 4)) (D / 4)
        (by omega) = 0 := by
      ext j; simp only [vecSlice_apply, shiftedPermVec_apply, Pi.zero_apply, sub_eq_zero,
        bmsF10OptVec_apply, Equiv.symm_apply_apply]
      simp [show ¬ (2 * (D / 4) + j.1 < D / 4) by omega]
    have hs3 : vecSlice (shiftedPermVec P o (bmsF10OptVec P o)) (3 * (D / 4)) (D - 3 * (D / 4))
        (by omega) = 0 := by
      ext j; simp only [vecSlice_apply, shiftedPermVec_apply, Pi.zero_apply, sub_eq_zero,
        bmsF10OptVec_apply, Equiv.symm_apply_apply]
      simp [show ¬ (3 * (D / 4) + j.1 < D / 4) by omega]
    have hs4 : vecSlice (shiftedPermVec P o (bmsF10OptVec P o)) 0 (D / 4) (by omega) =
        fun _ ↦ 1 := by ext j; simp [j.isLt]
    rw [bmsF10_apply, hs1, hs2, hs3, hs4, basisSphere_zero, basisProdRastrigin_zero,
      basisCone_zero, basisRosenbrock_ones]; norm_num
  refine ⟨by rw [bmsF10_apply]; linarith, hopt, fun h8 ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ hopt⟩⟩
  rw [bmsF10_apply] at heq
  have ha := (basisSphere_eq_zero_iff _).mp (by linarith)
  have hb := (basisProdRastrigin_eq_one_iff _).mp (by linarith)
  have hc := (basisCone_eq_zero_iff _).mp (by linarith)
  have hd := (basisRosenbrock_eq_zero_iff (d := D / 4) (by omega)
    (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))).mp (by linarith)
  ext i; let k := P.symm i; have hik : P k = i := Equiv.apply_symm_apply P i
  rw [bmsF10OptVec_apply]
  by_cases hk0 : k.1 < D / 4
  · have hkj := congrFun hd ⟨k.1, hk0⟩
    simp only [vecSlice_apply, shiftedPermVec_apply, zero_add] at hkj
    have heqP : P ⟨k.1, by omega⟩ = i := by convert hik using 1
    rw [heqP] at hkj; simp [k, hk0]; linarith
  · have hzero : x i - o i = 0 := by
      by_cases hk1 : k.1 < 2 * (D / 4)
      · have hkj := congrFun ha ⟨k.1 - D / 4, by omega⟩
        simp only [vecSlice_apply, shiftedPermVec_apply] at hkj
        have heqP : P ⟨D / 4 + (k.1 - D / 4), by omega⟩ = i :=
          (congrArg P (Fin.ext (by dsimp [k]; omega))).trans hik
        simpa [heqP] using hkj
      · by_cases hk2 : k.1 < 3 * (D / 4)
        · have hkj := congrFun hb ⟨k.1 - 2 * (D / 4), by omega⟩
          simp only [vecSlice_apply, shiftedPermVec_apply] at hkj
          have heqP : P ⟨2 * (D / 4) + (k.1 - 2 * (D / 4)), by omega⟩ = i :=
            (congrArg P (Fin.ext (by dsimp [k]; omega))).trans hik
          simpa [heqP] using hkj
        · have hkj := congrFun hc ⟨k.1 - 3 * (D / 4), by omega⟩
          simp only [vecSlice_apply, shiftedPermVec_apply] at hkj
          have heqP : P ⟨3 * (D / 4) + (k.1 - 3 * (D / 4)), by omega⟩ = i :=
            (congrArg P (Fin.ext (by dsimp [k]; omega))).trans hik
          simpa [heqP] using hkj
    simp [k, hk0]; linarith

/-- Global minimum bound and unique minimizer `x = o` for `bmsF11`. -/
theorem bmsF11_ge_one {D : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF11 P o x ∧ bmsF11 P o o = 1 ∧ (bmsF11 P o x = 1 ↔ x = o) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have h4 := basisSchwefel12_nonneg (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))
  have h := add4_ge_one_and_eq_of_0_1_0_0 h1 h2 h3 h4
  refine ⟨by rw [bmsF11_apply]; exact h.1, by simp, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF11_apply] at heq; obtain ⟨ha, hb, hc, hd⟩ := h.2 heq
  exact vecSlice_shiftedPermVec_eq_zero_of_all (s := {0, 1, 2, 3})
    (off := fun k ↦ if k = 0 then 0 else if k = 1 then D / 4 else if k = 2 then 2 * (D / 4)
      else 3 * (D / 4))
    (len := fun k ↦ if k = 0 then D / 4 else if k = 1 then D / 4 else if k = 2 then D / 4
      else D - 3 * (D / 4))
    (h := fun k _ ↦ by split_ifs <;> omega)
    (fun t ↦ by
      by_cases h0 : t.1 < D / 4
      · exact ⟨0, by simp, by simp [h0]⟩
      · by_cases h1' : t.1 < 2 * (D / 4)
        · exact ⟨1, by simp, by simp; omega⟩
        · by_cases h2' : t.1 < 3 * (D / 4)
          · exact ⟨2, by simp, by simp; omega⟩
          · exact ⟨3, by simp, by simp; omega⟩)
    fun k hk ↦ by fin_cases hk <;> [simpa using (basisSchwefel12_eq_zero_iff _).mp hd;
      simpa using (basisRastrigin_eq_zero_iff _).mp ha;
      simpa using (basisProdSq_eq_one_iff _).mp hb;
      simpa using (basisLogAbs_eq_zero_iff _).mp hc]

private lemma bmsQuarters_eq_o {D m : ℕ} {P : Equiv.Perm (Fin D)} {o x : Fin D → ℝ}
    (hdiv : 4 * m ∣ D) (hm : 0 < m)
    (hq1 : ∀ k : Fin ((D / 4) / m), vecSlice (shiftedPermVec P o x) (k.1 * m) m
      (bmsBlock_le_D k) = 0)
    (hq2 : vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega) = 0)
    (hq3 : vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega) = 0)
    (hq4 : vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega) = 0) :
    x = o := by
  have hm_div : m ∣ D / 4 := by
    rcases hdiv with ⟨q, hq⟩; refine ⟨q, ?_⟩
    rw [hq, show 4 * m * q = 4 * (m * q) by ring, Nat.mul_div_right _ (by norm_num)]
  rw [← shiftedPermVec_eq_zero_iff P o x]; ext t
  by_cases ht1 : t.1 < D / 4
  · have hj := congrFun (hq1 ⟨t.1 / m, Nat.div_lt_div_of_lt_of_dvd hm_div ht1⟩)
      ⟨t.1 % m, Nat.mod_lt _ hm⟩
    simp only [vecSlice_apply, Pi.zero_apply] at hj
    convert hj using 2; exact Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
  · by_cases ht2 : t.1 < 2 * (D / 4)
    · have hj := congrFun hq2 ⟨t.1 - D / 4, by omega⟩
      simp only [vecSlice_apply, Pi.zero_apply] at hj
      convert hj using 2; exact Fin.ext (by dsimp; omega)
    · by_cases ht3 : t.1 < 3 * (D / 4)
      · have hj := congrFun hq3 ⟨t.1 - 2 * (D / 4), by omega⟩
        simp only [vecSlice_apply, Pi.zero_apply] at hj
        convert hj using 2; exact Fin.ext (by dsimp; omega)
      · have hj := congrFun hq4 ⟨t.1 - 3 * (D / 4), by omega⟩
        simp only [vecSlice_apply, Pi.zero_apply] at hj
        convert hj using 2; exact Fin.ext (by dsimp; omega)

/-- Global minimum bound and unique minimizer `x = o` (`4 * m ∣ D`, `0 < m`, orthogonal `R`)
for `bmsF12`. -/
theorem bmsF12_ge_one {D m : ℕ} (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) :
    1 ≤ bmsF12 m P R o x ∧ bmsF12 m P R o o = 1 ∧
      (4 * m ∣ D → 0 < m → (∀ k, R k ∈ Matrix.orthogonalGroup (Fin m) ℝ) →
        (bmsF12 m P R o x = 1 ↔ x = o)) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have h4 : 0 ≤ ∑ k : Fin ((D / 4) / m),
      basisRotRastrigin (R k) (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) :=
    Finset.sum_nonneg fun k _ ↦ basisRotRastrigin_nonneg (R k) _
  refine ⟨by rw [bmsF12_apply]; linarith, by simp, fun hdiv hm hR ↦
    ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF12_apply] at heq
  have hd : ∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
      (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ basisRotRastrigin_nonneg (R k) _] at hd
  exact bmsQuarters_eq_o hdiv hm
    (fun k ↦ (basisRotRastrigin_eq_zero_iff (hR k) _).mp (hd k (Finset.mem_univ k)))
    ((basisRastrigin_eq_zero_iff _).mp (by linarith))
    ((basisProdSq_eq_one_iff _).mp (by linarith)) ((basisLogAbs_eq_zero_iff _).mp (by linarith))

/-- Global minimum bound and unique minimizer `x = o` (`4 * m ∣ D`, `0 < m`) for `bmsF13`. -/
theorem bmsF13_ge_one {D m : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF13 m P o x ∧ bmsF13 m P o o = 1 ∧
      (4 * m ∣ D → 0 < m → (bmsF13 m P o x = 1 ↔ x = o)) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have h4 : 0 ≤ ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) :=
    Finset.sum_nonneg fun k _ ↦ basisSchwefel12_nonneg _
  refine ⟨by rw [bmsF13_apply]; linarith, by simp, fun hdiv hm ↦
    ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF13_apply] at heq
  have hd : ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) = 0 := by
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ basisSchwefel12_nonneg _] at hd
  exact bmsQuarters_eq_o hdiv hm
    (fun k ↦ (basisSchwefel12_eq_zero_iff _).mp (hd k (Finset.mem_univ k)))
    ((basisRastrigin_eq_zero_iff _).mp (by linarith))
    ((basisProdSq_eq_one_iff _).mp (by linarith)) ((basisLogAbs_eq_zero_iff _).mp (by linarith))

/-- Global minimum bound and unique minimizer `x = o` (`4 * m ∣ D`, `0 < m`, orthogonal `R`)
for `bmsF14`. -/
theorem bmsF14_ge_one {D m : ℕ} (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o x : Fin D → ℝ) :
    1 ≤ bmsF14 m P R o x ∧ bmsF14 m P R o o = 1 ∧
      (4 * m ∣ D → 0 < m → (∀ k, R k ∈ Matrix.orthogonalGroup (Fin m) ℝ) →
        (bmsF14 m P R o x = 1 ↔ x = o)) := by
  have h1 := basisSphere_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdRastrigin
    (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisCone_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have hsum_nn : 0 ≤ ∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
      (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) :=
    Finset.sum_nonneg fun k _ ↦ basisRotRastrigin_nonneg (R k) _
  have h4 := Real.sqrt_nonneg (∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
      (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
  refine ⟨by rw [bmsF14_apply]; linarith, by simp, fun hdiv hm hR ↦
    ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF14_apply] at heq
  have hd : Real.sqrt (∑ k : Fin ((D / 4) / m), basisRotRastrigin (R k)
      (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) = 0 := by linarith
  rw [Real.sqrt_eq_zero hsum_nn,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ basisRotRastrigin_nonneg (R k) _] at hd
  exact bmsQuarters_eq_o hdiv hm
    (fun k ↦ (basisRotRastrigin_eq_zero_iff (hR k) _).mp (hd k (Finset.mem_univ k)))
    ((basisSphere_eq_zero_iff _).mp (by linarith))
    ((basisProdRastrigin_eq_one_iff _).mp (by linarith))
    ((basisCone_eq_zero_iff _).mp (by linarith))

/-- Global minimum bound and unique minimizer `x = o` (`4 * m ∣ D`, `0 < m`) for
`bmsF15Shifted`. -/
theorem bmsF15Shifted_ge_one {D m : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ) :
    1 ≤ bmsF15Shifted m P o x ∧ bmsF15Shifted m P o o = 1 ∧
      (4 * m ∣ D → 0 < m → (bmsF15Shifted m P o x = 1 ↔ x = o)) := by
  have h1 := basisRastrigin_nonneg (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega))
  have h2 := one_le_basisProdSq (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega))
  have h3 := basisLogAbs_nonneg
    (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))
  have hsum_nn : 0 ≤ ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) :=
    Finset.sum_nonneg fun k _ ↦ basisSchwefel12_nonneg _
  have h4 := Real.log_nonneg (by linarith : 1 ≤ 1 + ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
  refine ⟨by rw [bmsF15Shifted_apply]; linarith, by simp, fun hdiv hm ↦
    ⟨fun heq ↦ ?_, fun h ↦ h ▸ by simp⟩⟩
  rw [bmsF15Shifted_apply] at heq
  have hd : Real.log (1 + ∑ k : Fin ((D / 4) / m), basisSchwefel12
      (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) = 0 := by linarith
  have hsum0 : ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) = 0 := by
    rcases Real.log_eq_zero.mp hd with h | h | h <;> linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ basisSchwefel12_nonneg _] at hsum0
  exact bmsQuarters_eq_o hdiv hm
    (fun k ↦ (basisSchwefel12_eq_zero_iff _).mp (hsum0 k (Finset.mem_univ k)))
    ((basisRastrigin_eq_zero_iff _).mp (by linarith))
    ((basisProdSq_eq_one_iff _).mp (by linarith)) ((basisLogAbs_eq_zero_iff _).mp (by linarith))

/-- Strict positivity of the inner Schwefel sum in `bmsF15` whenever some coordinate in block `k`
differs from `o`. -/
theorem bmsF15_inner_pos_of_ne {D m : ℕ} (P : Equiv.Perm (Fin D)) (o x : Fin D → ℝ)
    {k : Fin ((D / 4) / m)}
    (hk : ∃ j : Fin m,
      x (P ⟨k.1 * m + j.1, lt_of_lt_of_le (by omega) (bmsBlock_le_D k)⟩) ≠
      o (P ⟨k.1 * m + j.1, lt_of_lt_of_le (by omega) (bmsBlock_le_D k)⟩)) :
    0 < ∑ r : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (r.1 * m) m (bmsBlock_le_D r)) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun r _ ↦ basisSchwefel12_nonneg _)
    (Finset.mem_univ k))
  rcases hk with ⟨j, hj⟩
  refine lt_of_le_of_ne (basisSchwefel12_nonneg _) (fun heq ↦ ?_)
  have hj0 := congrFun ((basisSchwefel12_eq_zero_iff _).mp heq.symm) j
  simp only [vecSlice_apply, shiftedPermVec_apply, Pi.zero_apply, sub_eq_zero] at hj0
  exact hj hj0

/-- Literal `bmsF15` is unbounded below on `boxDomain lb ub` near `o` inside the genuine logarithm
domain `(0, ∞)`: whenever `1 ≤ (D / 4) / m`, `1 ≤ m`, `o ∈ boxDomain lb ub`, and
`o (P ⟨0, _⟩) < ub (P ⟨0, _⟩)`, every real bound `B : ℝ` is beaten by a point `x ∈ boxDomain lb ub`
whose inner Schwefel sum is strictly positive. -/
theorem bmsF15_unbounded_below_near_opt {D m : ℕ} (P : Equiv.Perm (Fin D))
    (hdiv : 1 ≤ (D / 4) / m) (hm : 1 ≤ m) {lb ub o : Fin D → ℝ} (ho : o ∈ boxDomain lb ub)
    (hub : o (P ⟨0, by
      have : 0 * m + m ≤ D := bmsBlock_le_D ⟨0, hdiv⟩; omega⟩) <
      ub (P ⟨0, by have : 0 * m + m ≤ D := bmsBlock_le_D ⟨0, hdiv⟩; omega⟩))
    (B : ℝ) :
    ∃ x ∈ boxDomain lb ub,
      0 < ∑ k : Fin ((D / 4) / m),
        basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) ∧
      bmsF15 m P o x < B := by
  let k₀ : Fin ((D / 4) / m) := ⟨0, hdiv⟩
  have hD0 : 0 < D := by have := bmsBlock_le_D k₀; omega
  let i₀ : Fin D := P ⟨0, hD0⟩
  let δ : ℝ := min (ub i₀ - o i₀) (Real.exp ((B - 2) / 2) / Real.sqrt m)
  have hdiff_pos : 0 < ub i₀ - o i₀ := sub_pos.mpr hub
  have hrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hδ_pos : 0 < δ := lt_min hdiff_pos (div_pos (Real.exp_pos _) hrtm_pos)
  have hδ_le_ub : δ ≤ ub i₀ - o i₀ := min_le_left _ _
  have hδ_le_exp : δ ≤ Real.exp ((B - 2) / 2) / Real.sqrt m := min_le_right _ _
  let x : Fin D → ℝ := coordReplace o i₀ (o i₀ + δ)
  have hx_box : x ∈ boxDomain lb ub := by
    refine coordReplace_mem_boxDomain ho i₀ ⟨?_, ?_⟩
    · linarith [(mem_boxDomain_iff.mp ho i₀).1]
    · linarith
  have hslice_sep : ∀ (off len : ℕ) (hlen : off + len ≤ D) (hoff : 0 < off),
      vecSlice (shiftedPermVec P o x) off len hlen = 0 := by
    intro off len hlen hoff; ext j; simp only [vecSlice_apply, shiftedPermVec_apply, Pi.zero_apply]
    have hne : P ⟨off + j.1, by omega⟩ ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val (P.injective h); dsimp at this; omega
    simp [x, coordReplace_ne _ _ hne]
  have hs0 : vecSlice (shiftedPermVec P o x) (k₀.1 * m) m (bmsBlock_le_D k₀) =
      coordReplace (0 : Fin m → ℝ) ⟨0, hm⟩ δ := by
    ext j; simp only [vecSlice_apply, shiftedPermVec_apply, k₀, zero_mul, zero_add]
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp [x, i₀, coordReplace_same]
    · have hjv : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hjD : j.1 < D := lt_of_lt_of_le j.isLt (by have := bmsBlock_le_D k₀; omega)
      have hne : P ⟨j.1, hjD⟩ ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val (P.injective h); exact hjv this
      dsimp only [x]
      rw [coordReplace_ne o (o i₀ + δ) hne, sub_self, coordReplace_ne (0 : Fin m → ℝ) δ hj]; rfl
  have hother : ∀ k : Fin ((D / 4) / m), k ≠ k₀ →
      vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k) = 0 := fun k hk ↦
    hslice_sep (k.1 * m) m (bmsBlock_le_D k)
      (Nat.mul_pos (Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)) hm)
  have hsum_eq : ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) =
      (m : ℝ) * δ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hs0,
      basisSchwefel12_coordReplace_zero hm δ,
      Finset.sum_eq_zero (fun k hk ↦ by rw [hother k (Finset.mem_erase.mp hk).1,
        basisSchwefel12_zero]), add_zero]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinner_pos : 0 < ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)) := by
    rw [hsum_eq]; exact mul_pos hm_pos (sq_pos_of_pos hδ_pos)
  have hval : bmsF15 m P o x = 1 + Real.log ((m : ℝ) * δ ^ 2) := by
    rw [bmsF15_apply,
      hslice_sep (D / 4) (D / 4) (by omega) (by have := bmsBlock_le_quarter k₀; omega),
      hslice_sep (2 * (D / 4)) (D / 4) (by omega) (by have := bmsBlock_le_quarter k₀; omega),
      hslice_sep (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)
        (by have := bmsBlock_le_quarter k₀; omega),
      hsum_eq, basisRastrigin_zero, basisProdSq_zero, basisLogAbs_zero]; ring
  have hsq_bound : (m : ℝ) * δ ^ 2 ≤ Real.exp (B - 2) := by
    have hmul : δ * Real.sqrt m ≤ Real.exp ((B - 2) / 2) := (le_div_iff₀ hrtm_pos).mp hδ_le_exp
    have hsq : (δ * Real.sqrt m) ^ 2 ≤ (Real.exp ((B - 2) / 2)) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hδ_pos.le hrtm_pos.le, Real.exp_pos ((B - 2) / 2)]) hmul
    have hlhs : (δ * Real.sqrt m) ^ 2 = (m : ℝ) * δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
    have hrhs : (Real.exp ((B - 2) / 2)) ^ 2 = Real.exp (B - 2) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linarith
  have hlog_le : Real.log ((m : ℝ) * δ ^ 2) ≤ B - 2 := by
    calc Real.log ((m : ℝ) * δ ^ 2) ≤ Real.log (Real.exp (B - 2)) :=
          Real.log_le_log (mul_pos hm_pos (sq_pos_of_pos hδ_pos)) hsq_bound
      _ = B - 2 := Real.log_exp (B - 2)
  exact ⟨x, hx_box, hinner_pos, by rw [hval]; linarith⟩

end GlobalMinima

/-! ### 3. Coordinate and Partial Argmin Separability -/

section SeparabilityProperties

private theorem isCoordSeparableOn_two_slices {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {F₁ : (Fin (D / 2) → ℝ) → ℝ} {F₂ : (Fin (D - D / 2) → ℝ) → ℝ}
    (hF₁ : ∀ (Ωs : Fin (D / 2) → Set ℝ) (c' : Fin (D / 2) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₁)
    (hF₂ : ∀ (Ωs : Fin (D - D / 2) → Set ℝ) (c' : Fin (D - D / 2) → ℝ),
      c' ∈ Set.pi Set.univ Ωs → IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₂)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c
      (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
        F₂ (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))) := by
  let S : Fin 2 → Set (Fin D) :=
    ![bmsSliceSet P 0 (D / 2) (by omega), bmsSliceSet P (D / 2) (D - D / 2) (by omega)]
  let g : Fin 2 → (Fin D → ℝ) → ℝ :=
    ![fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)),
      fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))]
  have heq : (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 2) (by omega)) +
      F₂ (vecSlice (shiftedPermVec P o x) (D / 2) (D - D / 2) (by omega))) =
      fun x ↦ ∑ b : Fin 2, g b x := by ext x; simp [g, Fin.sum_univ_two]
  rw [heq]; refine isCoordSeparableOn_sum_disjoint_slices (S := S) hc ?_ ?_ ?_
  · intro i _ j _ hij; fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact disjoint_bmsSliceSet P (by omega) (by omega) (by omega)
  · intro b _; fin_cases b
    · exact (dependsOnlyOn_vecSlice_shiftedPerm P o 0 (D / 2) (by omega)).comp F₁
    · exact (dependsOnlyOn_vecSlice_shiftedPerm P o (D / 2) (D - D / 2) (by omega)).comp F₂
  · intro b _; fin_cases b
    · exact isCoordSeparableOn_comp_slice P o 0 (by omega) hc hF₁
    · exact isCoordSeparableOn_comp_slice P o (D / 2) (by omega) hc hF₂

private theorem isCoordSeparableOn_three_slices {D o₁ l₁ o₂ l₂ o₃ l₃ : ℕ}
    (h1 : o₁ + l₁ ≤ D) (h2 : o₂ + l₂ ≤ D) (h3 : o₃ + l₃ ≤ D)
    (h12 : o₁ + l₁ ≤ o₂) (h23 : o₂ + l₂ ≤ o₃) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {F₁ : (Fin l₁ → ℝ) → ℝ} {F₂ : (Fin l₂ → ℝ) → ℝ} {F₃ : (Fin l₃ → ℝ) → ℝ}
    (hF₁ : ∀ (Ωs : Fin l₁ → Set ℝ) (c' : Fin l₁ → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₁)
    (hF₂ : ∀ (Ωs : Fin l₂ → Set ℝ) (c' : Fin l₂ → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₂)
    (hF₃ : ∀ (Ωs : Fin l₃ → Set ℝ) (c' : Fin l₃ → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₃)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c
      (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) o₁ l₁ h1) +
        F₂ (vecSlice (shiftedPermVec P o x) o₂ l₂ h2) +
        F₃ (vecSlice (shiftedPermVec P o x) o₃ l₃ h3)) := by
  let S : Fin 3 → Set (Fin D) :=
    ![bmsSliceSet P o₁ l₁ h1, bmsSliceSet P o₂ l₂ h2, bmsSliceSet P o₃ l₃ h3]
  let g : Fin 3 → (Fin D → ℝ) → ℝ :=
    ![fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) o₁ l₁ h1),
      fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) o₂ l₂ h2),
      fun x ↦ F₃ (vecSlice (shiftedPermVec P o x) o₃ l₃ h3)]
  have heq : (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) o₁ l₁ h1) +
      F₂ (vecSlice (shiftedPermVec P o x) o₂ l₂ h2) +
      F₃ (vecSlice (shiftedPermVec P o x) o₃ l₃ h3)) =
      fun x ↦ ∑ b : Fin 3, g b x := by ext x; simp [g, Fin.sum_univ_three, add_assoc]
  rw [heq]; refine isCoordSeparableOn_sum_disjoint_slices (S := S) hc ?_ ?_ ?_
  · intro i _ j _ hij; fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact disjoint_bmsSliceSet P _ _ (by omega)
  · intro b _; fin_cases b
    · exact (dependsOnlyOn_vecSlice_shiftedPerm P o o₁ l₁ h1).comp F₁
    · exact (dependsOnlyOn_vecSlice_shiftedPerm P o o₂ l₂ h2).comp F₂
    · exact (dependsOnlyOn_vecSlice_shiftedPerm P o o₃ l₃ h3).comp F₃
  · intro b _; fin_cases b
    · exact isCoordSeparableOn_comp_slice P o o₁ h1 hc hF₁
    · exact isCoordSeparableOn_comp_slice P o o₂ h2 hc hF₂
    · exact isCoordSeparableOn_comp_slice P o o₃ h3 hc hF₃

/-- Single-coordinate separability of `bmsF1` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF1 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF1 P o) := by
  rw [bmsF1_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h) hc
/-- Single-coordinate separability of `bmsF2` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF2 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF2 P o) := by
  rw [bmsF2_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisSphere h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h) hc
/-- Single-coordinate separability of `bmsF3` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF3 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF3 P o) := by
  rw [bmsF3_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc
/-- Single-coordinate separability of `bmsF4` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF4 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF4 P o) := by
  rw [bmsF4_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisSphere h)
    (fun _ _ h ↦ isCoordSeparableOn_basisCone h) hc
/-- Single-coordinate separability of `bmsF5` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF5 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF5 P o) := by
  rw [bmsF5_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc
/-- Single-coordinate separability of `bmsF6` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF6 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF6 P o) := by
  rw [bmsF6_def]; exact isCoordSeparableOn_two_slices P o
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisCone h) hc
/-- Single-coordinate separability of `bmsF7` on any Cartesian box (`10 ∣ D`). -/
theorem isCoordSeparableOn_bmsF7 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF7 h10 P o) := by
  have hord : 2 * (D / 5) ≤ 7 * (D / 10) := by rcases h10 with ⟨q, rfl⟩; omega
  rw [bmsF7_def]; exact isCoordSeparableOn_three_slices (by omega) (by omega) (by omega)
    (by omega) (by omega) P o (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc
/-- Single-coordinate separability of `bmsF8` on any Cartesian box. -/
theorem isCoordSeparableOn_bmsF8 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF8 P o) := by
  rw [bmsF8_def]; exact isCoordSeparableOn_three_slices (by omega) (by omega) (by omega)
    (by omega) (by omega) P o (fun _ _ h ↦ isCoordSeparableOn_basisElliptic h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisCone h) hc
/-- Single-coordinate separability of `bmsF9` on any Cartesian box (`10 ∣ D`). -/
theorem isCoordSeparableOn_bmsF9 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c (bmsF9 h10 P o) := by
  have hord : 3 * (D / 10) ≤ 3 * (D / 5) := by rcases h10 with ⟨q, rfl⟩; omega
  rw [bmsF9_def]; exact isCoordSeparableOn_three_slices (by omega) (by omega) (by omega)
    (by omega) (by omega) P o (fun _ _ h ↦ isCoordSeparableOn_basisSphere h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc

/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF1` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF1 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF1 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF1 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF2` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF2 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF2 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF2 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF3` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF3 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF3 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF3 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF4` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF4 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF4 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF4 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF5` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF5 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF5 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF5 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF6` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF6 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF6 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF6 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF7` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF7 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF7 h10 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF7 h10 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF8` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF8 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF8 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF8 P o (by rwa [← boxDomain_def])
/-- Full coordinate separability (`IsFullySeparableOn`) of `bmsF9` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_bmsF9 {D : ℕ} (h10 : 10 ∣ D) (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {lb ub cv : Fin D → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv (bmsF9 h10 P o) := by
  rw [isFullySeparableOn_iff_isCoordSeparableOn, boxDomain_def]
  exact isCoordSeparableOn_bmsF9 h10 P o (by rwa [← boxDomain_def])

private theorem isArgminSeparableOn_bms_quarters {D : ℕ} {κ₀ : Type}
    (P : Equiv.Perm (Fin D)) (g₀ : (Fin D → ℝ) → ℝ) (G₀ : κ₀ → Set (Fin D)) (H₀ : ℝ → ℝ)
    (hdep₀ : DependsOnlyOn (bmsSliceSet P 0 (D / 4) (by omega)) g₀)
    (hsub₀ : ∀ r : κ₀, G₀ r ⊆ bmsSliceSet P 0 (D / 4) (by omega))
    {F₂ F₃ : (Fin (D / 4) → ℝ) → ℝ} {F₄ : (Fin (D - 3 * (D / 4)) → ℝ) → ℝ}
    (hF₂ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₂)
    (hF₃ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₃)
    (hF₄ : ∀ (Ωs : Fin (D - 3 * (D / 4)) → Set ℝ) (c' : Fin (D - 3 * (D / 4)) → ℝ),
      c' ∈ Set.pi Set.univ Ωs → IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₄)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    (hH₀ : StrictMonoOn H₀ (g₀ '' Set.pi Set.univ Ω))
    (hg₀ : IsArgminSeparableOn (Set.pi Set.univ Ω) G₀ c g₀) (o : Fin D → ℝ) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum κ₀ (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => G₀ k | Sum.inr j => {j.1})
      c (fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        F₃ (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        F₄ (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        H₀ (g₀ x)) := by
  let S : Fin 4 → Set (Fin D) :=
    ![bmsSliceSet P 0 (D / 4) (by omega), bmsSliceSet P (D / 4) (D / 4) (by omega),
      bmsSliceSet P (2 * (D / 4)) (D / 4) (by omega),
      bmsSliceSet P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)]
  let g : Fin 4 → (Fin D → ℝ) → ℝ :=
    ![g₀,
      fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)),
      fun x ↦ F₃ (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)),
      fun x ↦ F₄ (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega))]
  let H : Fin 4 → ℝ → ℝ := ![H₀, id, id, id]
  let κ : Fin 4 → Type := fun b ↦ match b with
    | 0 => κ₀ | 1 => bmsSliceSet P (D / 4) (D / 4) (by omega)
    | 2 => bmsSliceSet P (2 * (D / 4)) (D / 4) (by omega)
    | 3 => bmsSliceSet P (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)
  let G : ∀ b, κ b → Set (Fin D) := fun b r ↦ match b, r with
    | 0, k => G₀ k | 1, j => {j.1} | 2, j => {j.1} | 3, j => {j.1}
  have hblocks := isArgminSeparableOn_sum_blocks_comp (s := Finset.univ) (S := S) (κ := κ)
    (G := G) (g := g) (H := H) hc
    (fun i _ j _ hij ↦ by fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact disjoint_bmsSliceSet P _ _ (by omega))
    (fun b _ ↦ by
      fin_cases b
      · exact hdep₀
      · exact (dependsOnlyOn_vecSlice_shiftedPerm P o (D / 4) (D / 4) (by omega)).comp F₂
      · exact (dependsOnlyOn_vecSlice_shiftedPerm P o (2 * (D / 4)) (D / 4) (by omega)).comp F₃
      · exact (dependsOnlyOn_vecSlice_shiftedPerm P o (3 * (D / 4)) (D - 3 * (D / 4))
          (by omega)).comp F₄)
    (fun b _ r ↦ by
      fin_cases b
      · exact hsub₀ r
      · exact Set.singleton_subset_iff.mpr r.2
      · exact Set.singleton_subset_iff.mpr r.2
      · exact Set.singleton_subset_iff.mpr r.2)
    (fun b _ ↦ by fin_cases b <;> [exact hH₀; exact fun _ _ _ _ h ↦ h;
      exact fun _ _ _ _ h ↦ h; exact fun _ _ _ _ h ↦ h])
    (fun b _ ↦ by
      fin_cases b
      · exact hg₀
      · exact isCoordSeparableOn_comp_slice P o (D / 4) (by omega) hc hF₂
      · exact isCoordSeparableOn_comp_slice P o (2 * (D / 4)) (by omega) hc hF₃
      · exact isCoordSeparableOn_comp_slice P o (3 * (D / 4)) (by omega) hc hF₄)
  have hfeq : (fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
      F₃ (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
      F₄ (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
      H₀ (g₀ x)) = fun x ↦ ∑ b ∈ Finset.univ, H b (g b x) := by
    ext x; simp [g, H, Fin.sum_univ_four]; ring
  rw [hfeq, isArgminSeparableOn_iff]; intro x hx
  rw [(isArgminSeparableOn_iff.mp hblocks) hx]; constructor
  · intro h idx; rcases idx with k | ⟨i, hi⟩
    · exact h ⟨⟨0, Finset.mem_univ 0⟩, k⟩
    · rw [bmsSepQuartersSet_def] at hi; rcases hi with (hi1 | hi2) | hi3
      · exact h ⟨⟨1, Finset.mem_univ 1⟩, ⟨i, hi1⟩⟩
      · exact h ⟨⟨2, Finset.mem_univ 2⟩, ⟨i, hi2⟩⟩
      · exact h ⟨⟨3, Finset.mem_univ 3⟩, ⟨i, hi3⟩⟩
  · intro h ⟨⟨b, _⟩, r⟩; fin_cases b
    · exact h (Sum.inl r)
    · exact h (Sum.inr ⟨r.1, by rw [bmsSepQuartersSet_def]; exact Or.inl (Or.inl r.2)⟩)
    · exact h (Sum.inr ⟨r.1, by rw [bmsSepQuartersSet_def]; exact Or.inl (Or.inr r.2)⟩)
    · exact h (Sum.inr ⟨r.1, by rw [bmsSepQuartersSet_def]; exact Or.inr r.2⟩)

private theorem isArgminSeparableOn_bms_one_group {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {F₁ F₂ F₃ : (Fin (D / 4) → ℝ) → ℝ} {F₄ : (Fin (D - 3 * (D / 4)) → ℝ) → ℝ}
    (hF₂ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₂)
    (hF₃ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₃)
    (hF₄ : ∀ (Ωs : Fin (D - 3 * (D / 4)) → Set ℝ) (c' : Fin (D - 3 * (D / 4)) → ℝ),
      c' ∈ Set.pi Set.univ Ωs → IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₄)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun oG : Option (bmsSepQuartersSet P) ↦ match oG with
        | none => bmsSliceSet P 0 (D / 4) (by omega) | some j => {j.1})
      c (fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        F₃ (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        F₄ (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))) := by
  have hdep := (dependsOnlyOn_vecSlice_shiftedPerm P o 0 (D / 4) (by omega)).comp F₁
  have hg₀ : IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun _ : Unit ↦ bmsSliceSet P 0 (D / 4) (by omega)) c
      (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega))) := by
    rw [isArgminSeparableOn_iff]; intro x _; constructor
    · intro hmin _ y hy
      change F₁ (vecSlice (shiftedPermVec P o (coordSplice _ c x)) 0 (D / 4) (by omega)) ≤
        F₁ (vecSlice (shiftedPermVec P o (coordSplice _ c y)) 0 (D / 4) (by omega))
      have hx1 : (F₁ ∘ fun z ↦ vecSlice (shiftedPermVec P o z) 0 (D / 4) (by omega))
          (coordSplice (bmsSliceSet P 0 (D / 4) (by omega)) c x) =
          F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) :=
        hdep.coordSplice_right c x
      have hy1 : (F₁ ∘ fun z ↦ vecSlice (shiftedPermVec P o z) 0 (D / 4) (by omega))
          (coordSplice (bmsSliceSet P 0 (D / 4) (by omega)) c y) =
          F₁ (vecSlice (shiftedPermVec P o y) 0 (D / 4) (by omega)) :=
        hdep.coordSplice_right c y
      dsimp only [Function.comp_apply] at hx1 hy1; rw [hx1, hy1]; exact hmin hy
    · intro hslices y hy
      have hxy : F₁ (vecSlice (shiftedPermVec P o (coordSplice _ c x)) 0 (D / 4) (by omega)) ≤
          F₁ (vecSlice (shiftedPermVec P o (coordSplice _ c y)) 0 (D / 4) (by omega)) :=
        hslices () hy
      have hx1 : (F₁ ∘ fun z ↦ vecSlice (shiftedPermVec P o z) 0 (D / 4) (by omega))
          (coordSplice (bmsSliceSet P 0 (D / 4) (by omega)) c x) =
          F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)) :=
        hdep.coordSplice_right c x
      have hy1 : (F₁ ∘ fun z ↦ vecSlice (shiftedPermVec P o z) 0 (D / 4) (by omega))
          (coordSplice (bmsSliceSet P 0 (D / 4) (by omega)) c y) =
          F₁ (vecSlice (shiftedPermVec P o y) 0 (D / 4) (by omega)) :=
        hdep.coordSplice_right c y
      dsimp only [Function.comp_apply] at hx1 hy1; rw [hx1, hy1] at hxy; exact hxy
  have hq := isArgminSeparableOn_bms_quarters P
    (fun x ↦ F₁ (vecSlice (shiftedPermVec P o x) 0 (D / 4) (by omega)))
    (fun _ : Unit ↦ bmsSliceSet P 0 (D / 4) (by omega)) id hdep (fun _ ↦ Set.Subset.rfl)
    hF₂ hF₃ hF₄ hc (fun _ _ _ _ h ↦ h) hg₀ o
  rw [isArgminSeparableOn_iff]; intro x hx
  have hqx := (isArgminSeparableOn_iff.mp hq) hx
  dsimp only [id] at hqx; rw [hqx]; constructor
  · intro h oG; rcases oG with _ | j
    · exact h (Sum.inl ())
    · exact h (Sum.inr j)
  · intro h idx; rcases idx with _ | j
    · exact h none
    · exact h (some j)

private theorem isArgminSeparableOn_bms_multi_group {D m : ℕ} (P : Equiv.Perm (Fin D))
    (o : Fin D → ℝ) (F₁ : Fin ((D / 4) / m) → (Fin m → ℝ) → ℝ) {H₁ : ℝ → ℝ}
    {F₂ F₃ : (Fin (D / 4) → ℝ) → ℝ} {F₄ : (Fin (D - 3 * (D / 4)) → ℝ) → ℝ}
    (hF₂ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₂)
    (hF₃ : ∀ (Ωs : Fin (D / 4) → Set ℝ) (c' : Fin (D / 4) → ℝ), c' ∈ Set.pi Set.univ Ωs →
      IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₃)
    (hF₄ : ∀ (Ωs : Fin (D - 3 * (D / 4)) → Set ℝ) (c' : Fin (D - 3 * (D / 4)) → ℝ),
      c' ∈ Set.pi Set.univ Ωs → IsCoordSeparableOn (Set.pi Set.univ Ωs) c' F₄)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    (hH₁ : StrictMonoOn H₁ ((fun x ↦ ∑ k : Fin ((D / 4) / m),
      F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) '' Set.pi Set.univ Ω)) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (fun x ↦ F₂ (vecSlice (shiftedPermVec P o x) (D / 4) (D / 4) (by omega)) +
        F₃ (vecSlice (shiftedPermVec P o x) (2 * (D / 4)) (D / 4) (by omega)) +
        F₄ (vecSlice (shiftedPermVec P o x) (3 * (D / 4)) (D - 3 * (D / 4)) (by omega)) +
        H₁ (∑ k : Fin ((D / 4) / m),
          F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))) := by
  have hdisj_bk : (Set.univ : Set (Fin ((D / 4) / m))).PairwiseDisjoint
      (fun k ↦ bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k)) := by
    intro k₁ _ k₂ _ hne; refine disjoint_bmsSliceSet P _ _ ?_
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · left; exact Nat.le_trans (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt) le_rfl
    · right; exact Nat.le_trans (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt) le_rfl
  have hdep_bk : ∀ k, DependsOnlyOn (bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k))
      (fun x ↦ F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) :=
    fun k ↦ (dependsOnlyOn_vecSlice_shiftedPerm P o (k.1 * m) m _).comp (F₁ k)
  have hsub_bk : ∀ k : Fin ((D / 4) / m),
      bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) ⊆ bmsSliceSet P 0 (D / 4) (by omega) := by
    intro k i hi; rw [mem_bmsSliceSet_iff] at hi ⊢; have hq := bmsBlock_le_quarter k; omega
  have hadd_bk : IsAdditivelySeparableOn (Set.pi Set.univ Ω) Finset.univ
      (fun k ↦ bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k))
      (fun x ↦ ∑ k, F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) :=
    IsAdditivelySeparableOn.of_sum (Set.pi Set.univ Ω) (by simpa using hdisj_bk) fun k _ ↦ hdep_bk k
  have hdep₀ : DependsOnlyOn (bmsSliceSet P 0 (D / 4) (by omega))
      (fun x ↦ ∑ k ∈ Finset.univ,
        F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) :=
    DependsOnlyOn.sum fun k _ ↦ (hdep_bk k).mono (hsub_bk k)
  have hq := isArgminSeparableOn_bms_quarters P
    (fun x ↦ ∑ k : Fin ((D / 4) / m),
      F₁ k (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k)))
    (fun k ↦ bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k))
    H₁ hdep₀ hsub_bk hF₂ hF₃ hF₄ hc hH₁ (hadd_bk.isArgminSeparableOn_fintype hc) o
  rw [isArgminSeparableOn_iff] at hq ⊢; intro x hx
  have hqx := hq hx; refine ⟨fun h idx ↦ ?_, fun h ↦ hqx.mpr fun idx ↦ ?_⟩
  · rcases idx with k | j
    · exact (hqx.mp h) (Sum.inl k)
    · exact (hqx.mp h) (Sum.inr j)
  · rcases idx with k | j
    · exact h (Sum.inl k)
    · exact h (Sum.inr j)

/-- Partial argmin separability of `bmsF10` into one `D/4`-sized Rosenbrock block and singleton
separable quarters. -/
theorem isArgminSeparableOn_bmsF10 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun oG : Option (bmsSepQuartersSet P) ↦ match oG with
        | none => bmsSliceSet P 0 (D / 4) (by omega) | some j => {j.1}) c (bmsF10 P o) := by
  rw [bmsF10_def]; exact isArgminSeparableOn_bms_one_group P o
    (fun _ _ h ↦ isCoordSeparableOn_basisSphere h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisCone h) hc

/-- Partial argmin separability of `bmsF11` into one `D/4`-sized Schwefel block and singleton
separable quarters. -/
theorem isArgminSeparableOn_bmsF11 {D : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun oG : Option (bmsSepQuartersSet P) ↦ match oG with
        | none => bmsSliceSet P 0 (D / 4) (by omega) | some j => {j.1}) c (bmsF11 P o) := by
  rw [bmsF11_def]; exact isArgminSeparableOn_bms_one_group P o
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc

/-- Partial argmin separability of `bmsF12` into `(D/4)/m` rotated Rastrigin blocks and singleton
separable quarters. -/
theorem isArgminSeparableOn_bmsF12 {D m : ℕ} (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (bmsF12 m P R o) := by
  rw [bmsF12_def]; exact isArgminSeparableOn_bms_multi_group P o (fun k ↦ basisRotRastrigin (R k))
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h) (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc fun _ _ _ _ h ↦ h

/-- Partial argmin separability of `bmsF13` into `(D/4)/m` Schwefel blocks and singleton
separable quarters. -/
theorem isArgminSeparableOn_bmsF13 {D m : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (bmsF13 m P o) := by
  rw [bmsF13_def]; exact isArgminSeparableOn_bms_multi_group P o (fun _ ↦ basisSchwefel12)
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h) (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc fun _ _ _ _ h ↦ h

/-- Partial argmin separability of `bmsF14` into `(D/4)/m` rotated Rastrigin blocks (under `√·`)
and singleton separable quarters. -/
theorem isArgminSeparableOn_bmsF14 {D m : ℕ} (P : Equiv.Perm (Fin D))
    (R : Fin ((D / 4) / m) → Matrix (Fin m) (Fin m) ℝ) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (bmsF14 m P R o) := by
  rw [bmsF14_def]; exact isArgminSeparableOn_bms_multi_group P o (fun k ↦ basisRotRastrigin (R k))
    (fun _ _ h ↦ isCoordSeparableOn_basisSphere h)
    (fun _ _ h ↦ isCoordSeparableOn_basisProdRastrigin h)
    (fun _ _ h ↦ isCoordSeparableOn_basisCone h) hc
    (Real.strictMonoOn_sqrt.mono fun _ ⟨_, _, hx⟩ ↦
      hx ▸ Finset.sum_nonneg fun k _ ↦ basisRotRastrigin_nonneg (R k) _)

/-- Partial argmin separability of `bmsF15Shifted` into `(D/4)/m` Schwefel blocks and singleton
separable quarters. -/
theorem isArgminSeparableOn_bmsF15Shifted {D m : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (bmsF15Shifted m P o) := by
  rw [bmsF15Shifted_def]; exact isArgminSeparableOn_bms_multi_group P o (fun _ ↦ basisSchwefel12)
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h) (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc
    (strictMonoOn_log_one_add.mono fun _ ⟨_, _, hx⟩ ↦
      hx ▸ Finset.sum_nonneg fun _ _ ↦ basisSchwefel12_nonneg _)

/-- Partial argmin separability of literal `bmsF15` on boxes where the inner Schwefel sum stays
strictly positive. -/
theorem isArgminSeparableOn_bmsF15_pos {D m : ℕ} (P : Equiv.Perm (Fin D)) (o : Fin D → ℝ)
    {Ω : Fin D → Set ℝ} {c : Fin D → ℝ} (hc : c ∈ Set.pi Set.univ Ω)
    (hpos : ∀ x ∈ Set.pi Set.univ Ω, 0 < ∑ k : Fin ((D / 4) / m),
      basisSchwefel12 (vecSlice (shiftedPermVec P o x) (k.1 * m) m (bmsBlock_le_D k))) :
    IsArgminSeparableOn (Set.pi Set.univ Ω)
      (fun idx : Sum (Fin ((D / 4) / m)) (bmsSepQuartersSet P) ↦ match idx with
        | Sum.inl k => bmsSliceSet P (k.1 * m) m (bmsBlock_le_D k) | Sum.inr j => {j.1})
      c (bmsF15 m P o) := by
  rw [bmsF15_def]; exact isArgminSeparableOn_bms_multi_group P o (fun _ ↦ basisSchwefel12)
    (fun _ _ h ↦ isCoordSeparableOn_basisRastrigin h) (fun _ _ h ↦ isCoordSeparableOn_basisProdSq h)
    (fun _ _ h ↦ isCoordSeparableOn_basisLogAbs h) hc
    (Real.strictMonoOn_log.mono fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hpos x hx)

end SeparabilityProperties

end Papers.arxiv_2403_01192
