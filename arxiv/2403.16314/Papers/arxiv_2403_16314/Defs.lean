module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Economic Lot-Sizing with Piecewise Concave / Linear Production Costs: Definitions

This module defines the mathematical problem instances, feasible production schedules, inventory
dynamics, regeneration/fractional period terminology, cumulative demands, production arrangement
vectors, and combinatorial cardinality bounds for Kleitos Papadopoulos,
*"A Novel exact algorithm for economic lot-sizing with piecewise linear production costs"*
(`arXiv:2403.16314`, Sections 1, 4, and 5).

## Indexing Convention

For a planning horizon of `T` periods, periods are indexed by `Fin T` (`0, 1, ..., T - 1`),
corresponding to periods `1, 2, ..., T` in `arXiv:2403.16314`. Inventory levels `inventory d X k`
are indexed by `k ∈ {0, 1, ..., T}` with boundary conditions `I 0 = 0` and `I T = 0`, and
cumulative demand `cumDemand d u v` sums over the half-open interval `[u, v)` (`u, ..., v - 1`).
Stationary breakpoints `0 = B 0 < B 1 < ... < B m` are indexed by `Fin (m + 1)`, with upper
interval `(B m, +∞)` (`B.upper (Fin.last m) = ⊤`).

## Main definitions

* `Papers.arxiv_2403_16314.Breakpoints`: strictly increasing stationary breakpoints starting at 0.
* `Papers.arxiv_2403_16314.ELSPCInstance`: ELS instance with piecewise concave production costs.
* `Papers.arxiv_2403_16314.ELSPLInstance`: ELS instance with piecewise linear production costs.
* `Papers.arxiv_2403_16314.FeasibleSchedule`, `totalCost`, `IsOptimalSchedule`: the mathematical
  program (1)–(4).
* `Papers.arxiv_2403_16314.HasAtMostOneFractionalBetweenRegen`: structural property of Lemma 1.
* `Papers.arxiv_2403_16314.ArrVec`, `nu`, `omega`, `PiK`, `PiLe`, `hatPiPrime`, `tildePiPrime`:
  production arrangement vectors and slices from Sections 4–5.

## Main results

* `Papers.arxiv_2403_16314.card_PiK`: exact stars-and-bars cardinality `|Π_k| = choose (k + m) m`.
* `Papers.arxiv_2403_16314.card_PiLe`: exact cardinality `|Π_{≤ k}| = choose (k + m + 1) (m + 1)`.
* `Papers.arxiv_2403_16314.card_PiK_le`, `card_PiLe_le`: polynomial upper bounds
  `≤ (k + 1) ^ m` and `≤ (k + 1) ^ (m + 1)`.
-/

public section

namespace Papers.arxiv_2403_16314

/-! ### Stationary Breakpoints and Piece Partition -/

/-- Stationary production-cost breakpoints `0 = B 0 < B 1 < ... < B m` with implicit top
capacity `B_{m+1} = +∞` (Section 1 of `arXiv:2403.16314`). -/
@[ext]
structure Breakpoints (m : ℕ) where
  /-- The `m + 1` finite breakpoints `B 0, B 1, ..., B m`. -/
  val : Fin (m + 1) → ℝ
  /-- `B 0 = 0`. -/
  val_zero : val 0 = 0
  /-- Strict monotonicity `B 0 < B 1 < ... < B m`. -/
  strictMono : StrictMono val

namespace Breakpoints

variable {m : ℕ} (B : Breakpoints m)

/-- Every breakpoint `B ℓ` is nonnegative. -/
theorem val_nonneg (ℓ : Fin (m + 1)) : 0 ≤ B.val ℓ := by
  rw [← B.val_zero]
  exact B.strictMono.monotone (Fin.zero_le ℓ)

/-- Every positive-index breakpoint `B ℓ` (`ℓ ≠ 0`) is strictly positive. -/
theorem val_pos {ℓ : Fin (m + 1)} (hℓ : ℓ ≠ 0) : 0 < B.val ℓ := by
  rw [← B.val_zero]
  exact B.strictMono (Fin.pos_of_ne_zero hℓ)

/-- Upper endpoint of the `ℓ`-th piece interval `(B ℓ, B.upper ℓ]`, equal to `B (ℓ + 1)` for
`ℓ < m` and `⊤` (`+∞`) for `ℓ = m`. -/
def upper (ℓ : Fin (m + 1)) : WithTop ℝ :=
  if h : ℓ.val + 1 < m + 1 then (B.val ⟨ℓ.val + 1, h⟩ : WithTop ℝ) else ⊤

/-- Upper endpoint of a non-final piece `ℓ.castSucc` is `B ℓ.succ`. -/
@[simp]
theorem upper_castSucc (ℓ : Fin m) : B.upper ℓ.castSucc = (B.val ℓ.succ : WithTop ℝ) := by
  simp only [upper, Fin.val_castSucc, Fin.is_lt, Nat.add_lt_add_iff_right, ↓reduceDIte]
  rfl

/-- Upper endpoint of the final piece `Fin.last m` is `⊤`. -/
@[simp]
theorem upper_last : B.upper (Fin.last m) = ⊤ := by
  simp [upper]

/-- Upper endpoint of a non-final piece `ℓ` (`ℓ.val + 1 < m + 1`) is `B (ℓ + 1)`. -/
theorem upper_eq_coe {ℓ : Fin (m + 1)} (h : ℓ.val + 1 < m + 1) :
    B.upper ℓ = (B.val ⟨ℓ.val + 1, h⟩ : WithTop ℝ) := by
  simp [upper, h]

/-- Upper endpoint of the final piece (`¬ ℓ.val + 1 < m + 1`) is `⊤`. -/
theorem upper_eq_top {ℓ : Fin (m + 1)} (h : ¬ ℓ.val + 1 < m + 1) :
    B.upper ℓ = ⊤ := by
  simp [upper, h]

/-- The lower endpoint of piece `ℓ` is strictly less than its upper endpoint. -/
theorem val_lt_upper (ℓ : Fin (m + 1)) : (B.val ℓ : WithTop ℝ) < B.upper ℓ := by
  unfold upper
  split_ifs with h
  · exact WithTop.coe_lt_coe.mpr (B.strictMono (show ℓ < ⟨ℓ.val + 1, h⟩ by
      simp [Fin.lt_def]))
  · exact WithTop.coe_lt_top _

/-- Half-open piece membership `x ∈ (B ℓ, B.upper ℓ]`. -/
structure InPiece (ℓ : Fin (m + 1)) (x : ℝ) : Prop where
  /-- Strictly above the lower breakpoint `B ℓ`. -/
  val_lt : B.val ℓ < x
  /-- At most the upper endpoint `B.upper ℓ`. -/
  le_upper : (x : WithTop ℝ) ≤ B.upper ℓ

/-- Closed piece interval `[B ℓ, B.upper ℓ]` (i.e., `[B ℓ, B (ℓ + 1)]` or `[B m, +∞)`). -/
def closedPiece (ℓ : Fin (m + 1)) : Set ℝ :=
  {x : ℝ | B.val ℓ ≤ x ∧ (x : WithTop ℝ) ≤ B.upper ℓ}

/-- Membership characterization for `B.closedPiece ℓ`. -/
theorem mem_closedPiece_iff {ℓ : Fin (m + 1)} {x : ℝ} :
    x ∈ B.closedPiece ℓ ↔ B.val ℓ ≤ x ∧ (x : WithTop ℝ) ≤ B.upper ℓ := by
  rfl

/-- Every closed piece `[B ℓ, B.upper ℓ]` is convex in `ℝ`. -/
theorem convex_closedPiece (ℓ : Fin (m + 1)) : Convex ℝ (B.closedPiece ℓ) := by
  unfold closedPiece upper
  split_ifs with h
  · have heq : {x : ℝ | B.val ℓ ≤ x ∧ (x : WithTop ℝ) ≤ (B.val ⟨ℓ.val + 1, h⟩ : WithTop ℝ)} =
        Set.Icc (B.val ℓ) (B.val ⟨ℓ.val + 1, h⟩) := by
      ext x
      simp [WithTop.coe_le_coe]
    rw [heq]
    exact convex_Icc _ _
  · have heq : {x : ℝ | B.val ℓ ≤ x ∧ (x : WithTop ℝ) ≤ ⊤} = Set.Ici (B.val ℓ) := by
      ext x
      simp
    rw [heq]
    exact convex_Ici _

/-- `B ℓ` belongs to `B.closedPiece ℓ`. -/
theorem val_mem_closedPiece (ℓ : Fin (m + 1)) : B.val ℓ ∈ B.closedPiece ℓ :=
  ⟨le_rfl, (B.val_lt_upper ℓ).le⟩

/-- `B ℓ.succ` belongs to `B.closedPiece ℓ.castSucc`. -/
theorem val_succ_mem_closedPiece_castSucc (ℓ : Fin m) :
    B.val ℓ.succ ∈ B.closedPiece ℓ.castSucc := by
  refine ⟨(B.strictMono Fin.castSucc_lt_succ).le, ?_⟩
  rw [upper_castSucc]

/-- `InPiece ℓ x` implies `x ∈ closedPiece ℓ`. -/
theorem InPiece.mem_closedPiece {ℓ : Fin (m + 1)} {x : ℝ} (h : B.InPiece ℓ x) :
    x ∈ B.closedPiece ℓ :=
  ⟨h.1.le, h.2⟩

/-- `InPiece ℓ x` implies `0 < x`. -/
theorem InPiece.pos {ℓ : Fin (m + 1)} {x : ℝ} (h : B.InPiece ℓ x) : 0 < x :=
  lt_of_le_of_lt (B.val_nonneg ℓ) h.1

/-- The unique piece index `ℓ` with `B ℓ < x ≤ B.upper ℓ` for `x > 0` (and `0` for `x ≤ 0`). -/
noncomputable def pieceOf (x : ℝ) : Fin (m + 1) := by
  classical
  exact (Finset.univ.filter fun ℓ : Fin (m + 1) ↦ ℓ = 0 ∨ B.val ℓ < x).max'
    ⟨0, by simp⟩

/-- For any `x > 0`, `x` lies in piece `B.pieceOf x`. -/
theorem inPiece_pieceOf {x : ℝ} (hx : 0 < x) : B.InPiece (B.pieceOf x) x := by
  classical
  let S := Finset.univ.filter fun ℓ : Fin (m + 1) ↦ ℓ = 0 ∨ B.val ℓ < x
  have h0S : (0 : Fin (m + 1)) ∈ S := by simp [S]
  have hmem : B.pieceOf x ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hlow : B.val (B.pieceOf x) < x := by
    rcases hmem with h0 | hlt
    · rw [h0, B.val_zero]; exact hx
    · exact hlt
  refine ⟨hlow, ?_⟩
  unfold upper
  split_ifs with hlt
  · rw [WithTop.coe_le_coe]
    by_contra hgt
    push Not at hgt
    let ℓ₁ : Fin (m + 1) := ⟨(B.pieceOf x).val + 1, hlt⟩
    have h1 : ℓ₁ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr hgt
    have hle : ℓ₁ ≤ B.pieceOf x := Finset.le_max' S ℓ₁ h1
    exact Nat.not_succ_le_self (B.pieceOf x).val hle
  · exact le_top

/-- Uniqueness of the piece index: `B.InPiece ℓ x` forces `B.pieceOf x = ℓ`. -/
theorem pieceOf_eq_of_inPiece {ℓ : Fin (m + 1)} {x : ℝ} (h : B.InPiece ℓ x) :
    B.pieceOf x = ℓ := by
  classical
  let S := Finset.univ.filter fun i : Fin (m + 1) ↦ i = 0 ∨ B.val i < x
  have h0S : (0 : Fin (m + 1)) ∈ S := by simp [S]
  have hℓS : ℓ ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr h.1
  apply le_antisymm
  · apply Finset.max'_le S ⟨0, h0S⟩
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with rfl | hlt
    · exact Fin.zero_le ℓ
    · by_contra hgt
      push Not at hgt
      have hsucc : ℓ.val + 1 < m + 1 := Nat.lt_of_le_of_lt hgt i.isLt
      have hle1 : (⟨ℓ.val + 1, hsucc⟩ : Fin (m + 1)) ≤ i := hgt
      have hval1 : B.val ⟨ℓ.val + 1, hsucc⟩ ≤ B.val i := B.strictMono.monotone hle1
      have hup := h.2
      simp only [upper, hsucc, ↓reduceDIte, WithTop.coe_le_coe] at hup
      linarith
  · exact Finset.le_max' S ℓ hℓS

/-- Pieces are pairwise disjoint. -/
theorem InPiece.eq_of_inPiece {ℓ₁ ℓ₂ : Fin (m + 1)} {x : ℝ}
    (h₁ : B.InPiece ℓ₁ x) (h₂ : B.InPiece ℓ₂ x) : ℓ₁ = ℓ₂ := by
  rw [← B.pieceOf_eq_of_inPiece h₁, B.pieceOf_eq_of_inPiece h₂]

/-- For `ℓ : Fin m`, the positive breakpoint `B ℓ.succ` lies in piece `ℓ.castSucc`. -/
theorem inPiece_val_succ (ℓ : Fin m) : B.InPiece ℓ.castSucc (B.val ℓ.succ) := by
  refine ⟨B.strictMono Fin.castSucc_lt_succ, ?_⟩
  rw [upper_castSucc]

/-- For `ℓ : Fin m`, `B.pieceOf (B.val ℓ.succ) = ℓ.castSucc`. -/
@[simp]
theorem pieceOf_val_succ (ℓ : Fin m) : B.pieceOf (B.val ℓ.succ) = ℓ.castSucc :=
  B.pieceOf_eq_of_inPiece (B.inPiece_val_succ ℓ)

end Breakpoints

/-! ### ELS-PC and ELS-PL Problem Instances -/

/-- An instance of the Economic Lot-Sizing problem with Piecewise Concave production costs
(ELS-PC, Sections 1 and 4 of `arXiv:2403.16314`). -/
@[ext]
structure ELSPCInstance (T m : ℕ) where
  /-- Stationary breakpoints `0 = B 0 < B 1 < ... < B m` (with `B_{m+1} = +∞`). -/
  breakpoints : Breakpoints m
  /-- Period demands `d_0, ..., d_{T-1}`. -/
  demand : Fin T → ℝ
  /-- Inventory holding/backlogging cost `H_j : ℝ → ℝ` for each period `j`. -/
  invCost : Fin T → ℝ → ℝ
  /-- Zero inventory incurs zero cost: `H_j(0) = 0`. -/
  invCost_zero : ∀ j, invCost j 0 = 0
  /-- `H_j` is concave on `(-∞, 0]`. -/
  invCost_concave_nonpos : ∀ j, ConcaveOn ℝ (Set.Iic 0) (invCost j)
  /-- `H_j` is concave on `[0, +∞)`. -/
  invCost_concave_nonneg : ∀ j, ConcaveOn ℝ (Set.Ici 0) (invCost j)
  /-- Concave production cost branch `P_{j, ℓ}` on the closed piece `[B ℓ, B.upper ℓ]`. -/
  prodPiece : Fin T → Fin (m + 1) → ℝ → ℝ
  /-- Each branch `P_{j, ℓ}` is concave on `[B ℓ, B.upper ℓ]`. -/
  prodPiece_concave : ∀ j ℓ, ConcaveOn ℝ (breakpoints.closedPiece ℓ) (prodPiece j ℓ)

namespace ELSPCInstance

variable {T m : ℕ} (inst : ELSPCInstance T m)

/-- Real-valued production cost `P_j(x)` for `x ≥ 0`: `0` at `x = 0`, and `prodPiece j ℓ x` on
`(B ℓ, B.upper ℓ]`. (For `x < 0`, see `prodCostExt`.) -/
noncomputable def prodCostReal (j : Fin T) (x : ℝ) : ℝ :=
  if x = 0 then 0 else inst.prodPiece j (inst.breakpoints.pieceOf x) x

/-- Extended production cost `P_j(x) ∈ ℝ ∪ {+∞}`: `+∞` for `x < 0`, `0` for `x = 0`, and
`prodPiece j ℓ x` for `x ∈ (B ℓ, B.upper ℓ]`. -/
noncomputable def prodCostExt (j : Fin T) (x : ℝ) : WithTop ℝ :=
  if x < 0 then ⊤ else (inst.prodCostReal j x : WithTop ℝ)

/-- `P_j(0) = 0` (real-valued). -/
@[simp]
theorem prodCostReal_zero (j : Fin T) : inst.prodCostReal j 0 = 0 := by
  simp [prodCostReal]

/-- `P_j(0) = 0` (extended-valued). -/
@[simp]
theorem prodCostExt_zero (j : Fin T) : inst.prodCostExt j 0 = (0 : ℝ) := by
  simp [prodCostExt]

/-- `P_j(x) = ⊤` for `x < 0`. -/
theorem prodCostExt_of_neg (j : Fin T) {x : ℝ} (hx : x < 0) : inst.prodCostExt j x = ⊤ := by
  simp [prodCostExt, hx]

/-- `P_j(x) = (prodCostReal j x : WithTop ℝ)` for `0 ≤ x`. -/
theorem prodCostExt_of_nonneg (j : Fin T) {x : ℝ} (hx : 0 ≤ x) :
    inst.prodCostExt j x = (inst.prodCostReal j x : WithTop ℝ) := by
  simp [prodCostExt, not_lt.mpr hx]

/-- On piece `ℓ`, `prodCostReal j x = prodPiece j ℓ x`. -/
theorem prodCostReal_eq_of_inPiece (j : Fin T) {ℓ : Fin (m + 1)} {x : ℝ}
    (hx : inst.breakpoints.InPiece ℓ x) :
    inst.prodCostReal j x = inst.prodPiece j ℓ x := by
  have hne : x ≠ 0 := ne_of_gt hx.pos
  simp [prodCostReal, hne, inst.breakpoints.pieceOf_eq_of_inPiece hx]

/-- On piece `ℓ`, `prodCostExt j x = prodPiece j ℓ x`. -/
theorem prodCostExt_eq_of_inPiece (j : Fin T) {ℓ : Fin (m + 1)} {x : ℝ}
    (hx : inst.breakpoints.InPiece ℓ x) :
    inst.prodCostExt j x = (inst.prodPiece j ℓ x : WithTop ℝ) := by
  rw [inst.prodCostExt_of_nonneg j hx.pos.le, inst.prodCostReal_eq_of_inPiece j hx]

/-- At `B ℓ.succ`, `prodCostReal j (B ℓ.succ) = prodPiece j ℓ.castSucc (B ℓ.succ)`. -/
theorem prodCostReal_val_succ (j : Fin T) (ℓ : Fin m) :
    inst.prodCostReal j (inst.breakpoints.val ℓ.succ) =
      inst.prodPiece j ℓ.castSucc (inst.breakpoints.val ℓ.succ) :=
  inst.prodCostReal_eq_of_inPiece j (inst.breakpoints.inPiece_val_succ ℓ)

/-- Lower semicontinuity (no downward jump) of `P_j` from the right at every breakpoint
`B 0, ..., B m`. Required for Swoveland's Lemma (Lemma 1); see `Swoveland.lean`. -/
structure IsLowerSemicontAtBreakpoints : Prop where
  /-- Nonnegative setup jump at `B 0 = 0`: `0 ≤ P_{j, 0}(0)`. -/
  zero_le : ∀ j : Fin T, 0 ≤ inst.prodPiece j 0 0
  /-- No downward jump at each positive breakpoint `B ℓ.succ`. -/
  step_le : ∀ (j : Fin T) (ℓ : Fin m),
    inst.prodPiece j ℓ.castSucc (inst.breakpoints.val ℓ.succ) ≤
      inst.prodPiece j ℓ.succ (inst.breakpoints.val ℓ.succ)

/-- Under `IsLowerSemicontAtBreakpoints`, `prodCostReal j x ≤ prodPiece j ℓ x` on the entire
closed piece `[B ℓ, B.upper ℓ]`. -/
theorem prodCostReal_le_prodPiece (hlsc : inst.IsLowerSemicontAtBreakpoints) (j : Fin T)
    (ℓ : Fin (m + 1)) {x : ℝ} (hx : x ∈ inst.breakpoints.closedPiece ℓ) :
    inst.prodCostReal j x ≤ inst.prodPiece j ℓ x := by
  rcases lt_or_eq_of_le hx.1 with hlt | rfl
  · exact le_of_eq (inst.prodCostReal_eq_of_inPiece j ⟨hlt, hx.2⟩)
  · refine Fin.cases ?_ ?_ ℓ
    · rw [inst.breakpoints.val_zero, inst.prodCostReal_zero]
      exact hlsc.zero_le j
    · intro k
      rw [inst.prodCostReal_val_succ j k]
      exact hlsc.step_le j k

end ELSPCInstance

/-- An instance of the Economic Lot-Sizing problem with Piecewise Linear production costs
(ELS-PL, Section 1 of `arXiv:2403.16314`), where `P_j(x) = s_{j,ℓ} + p_{j,ℓ} x` on
`(B ℓ, B.upper ℓ]`. -/
@[ext]
structure ELSPLInstance (T m : ℕ) where
  /-- Stationary breakpoints `0 = B 0 < B 1 < ... < B m` (with `B_{m+1} = +∞`). -/
  breakpoints : Breakpoints m
  /-- Period demands `d_0, ..., d_{T-1}`. -/
  demand : Fin T → ℝ
  /-- Inventory holding/backlogging cost `H_j : ℝ → ℝ` for each period `j`. -/
  invCost : Fin T → ℝ → ℝ
  /-- Zero inventory incurs zero cost: `H_j(0) = 0`. -/
  invCost_zero : ∀ j, invCost j 0 = 0
  /-- `H_j` is concave on `(-∞, 0]`. -/
  invCost_concave_nonpos : ∀ j, ConcaveOn ℝ (Set.Iic 0) (invCost j)
  /-- `H_j` is concave on `[0, +∞)`. -/
  invCost_concave_nonneg : ∀ j, ConcaveOn ℝ (Set.Ici 0) (invCost j)
  /-- Fixed setup cost `s_{j, ℓ}` on piece `ℓ` in period `j`. -/
  setupCost : Fin T → Fin (m + 1) → ℝ
  /-- Variable unit production cost `p_{j, ℓ}` on piece `ℓ` in period `j`. -/
  unitCost : Fin T → Fin (m + 1) → ℝ

namespace ELSPLInstance

variable {T m : ℕ} (inst : ELSPLInstance T m)

/-- Every `ELSPLInstance` is an `ELSPCInstance` with affine (hence concave) production pieces
`x ↦ s_{j, ℓ} + p_{j, ℓ} * x`. -/
@[expose] def toELSPCInstance : ELSPCInstance T m where
  breakpoints := inst.breakpoints
  demand := inst.demand
  invCost := inst.invCost
  invCost_zero := inst.invCost_zero
  invCost_concave_nonpos := inst.invCost_concave_nonpos
  invCost_concave_nonneg := inst.invCost_concave_nonneg
  prodPiece j ℓ x := inst.setupCost j ℓ + inst.unitCost j ℓ * x
  prodPiece_concave j ℓ := by
    refine ⟨inst.breakpoints.convex_closedPiece ℓ, ?_⟩
    intro x _ y _ a b _ _ hab
    have : a * (inst.setupCost j ℓ + inst.unitCost j ℓ * x) +
        b * (inst.setupCost j ℓ + inst.unitCost j ℓ * y) =
        (a + b) * inst.setupCost j ℓ + inst.unitCost j ℓ * (a * x + b * y) := by ring
    simp only [smul_eq_mul]
    rw [this, hab, one_mul]

/-- The affine branch evaluation on `toELSPCInstance`. -/
@[simp]
theorem toELSPCInstance_prodPiece (j : Fin T) (ℓ : Fin (m + 1)) (x : ℝ) :
    inst.toELSPCInstance.prodPiece j ℓ x = inst.setupCost j ℓ + inst.unitCost j ℓ * x := by
  simp [toELSPCInstance]

/-- The breakpoints of `toELSPCInstance` coincide with `inst.breakpoints`. -/
@[simp]
theorem toELSPCInstance_breakpoints : inst.toELSPCInstance.breakpoints = inst.breakpoints := by
  simp [toELSPCInstance]

/-- The demand of `toELSPCInstance` coincides with `inst.demand`. -/
@[simp]
theorem toELSPCInstance_demand : inst.toELSPCInstance.demand = inst.demand := by
  simp [toELSPCInstance]

/-- The inventory cost of `toELSPCInstance` coincides with `inst.invCost`. -/
@[simp]
theorem toELSPCInstance_invCost : inst.toELSPCInstance.invCost = inst.invCost := by
  simp [toELSPCInstance]

/-- On piece `ℓ`, the extended production cost is `s_{j, ℓ} + p_{j, ℓ} * x`. -/
theorem prodCostExt_eq_of_inPiece (j : Fin T) {ℓ : Fin (m + 1)} {x : ℝ}
    (hx : inst.breakpoints.InPiece ℓ x) :
    inst.toELSPCInstance.prodCostExt j x =
      ((inst.setupCost j ℓ + inst.unitCost j ℓ * x : ℝ) : WithTop ℝ) :=
  inst.toELSPCInstance.prodCostExt_eq_of_inPiece j hx

end ELSPLInstance

/-! ### Cumulative Demands, Inventory Dynamics, and Mathematical Program (1)–(4) -/

/-- Cumulative demand `D(u, v) = ∑_{k ∈ [u, v)} d_k` over periods `u, ..., v - 1`
(0 if `v ≤ u` or out of bounds). -/
def cumDemand {T : ℕ} (d : Fin T → ℝ) (u v : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico u v, if h : k < T then d ⟨k, h⟩ else 0

/-- `cumDemand d u v = 0` when `v ≤ u`. -/
theorem cumDemand_eq_zero_of_le {T : ℕ} (d : Fin T → ℝ) {u v : ℕ} (h : v ≤ u) :
    cumDemand d u v = 0 := by
  simp [cumDemand, Finset.Ico_eq_empty_of_le h]

/-- `cumDemand d u u = 0`. -/
@[simp]
theorem cumDemand_self {T : ℕ} (d : Fin T → ℝ) (u : ℕ) : cumDemand d u u = 0 :=
  cumDemand_eq_zero_of_le d le_rfl

/-- Additive splitting of cumulative demand: `D(u, w) = D(u, v) + D(v, w)` for `u ≤ v ≤ w`. -/
theorem cumDemand_add {T : ℕ} (d : Fin T → ℝ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    cumDemand d u v + cumDemand d v w = cumDemand d u w := by
  simp only [cumDemand]
  exact Finset.sum_Ico_consecutive _ huv hvw

/-- Extending cumulative demand on the right by one period `v < T`. -/
theorem cumDemand_succ_right {T : ℕ} (d : Fin T → ℝ) {u v : ℕ} (huv : u ≤ v) (hv : v < T) :
    cumDemand d u (v + 1) = cumDemand d u v + d ⟨v, hv⟩ := by
  simp only [cumDemand]
  rw [Finset.sum_Ico_succ_top huv]
  simp [hv]

/-- Peeling off the left period `u < v ≤ T` from cumulative demand. -/
theorem cumDemand_succ_left {T : ℕ} (d : Fin T → ℝ) {u v : ℕ} (huv : u < v) (hu : u < T) :
    cumDemand d u v = d ⟨u, hu⟩ + cumDemand d (u + 1) v := by
  simp only [cumDemand]
  rw [Finset.sum_eq_sum_Ico_succ_bot huv]
  simp [hu]

/-- Full-horizon cumulative demand `D(0, T) = ∑ j : Fin T, d j`. -/
theorem cumDemand_zero_top {T : ℕ} (d : Fin T → ℝ) :
    cumDemand d 0 T = ∑ j : Fin T, d j := by
  unfold cumDemand
  rw [Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ if h : k < T then d ⟨k, h⟩ else 0) T]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [j.isLt]

/-- Nonnegative demands imply `cumDemand d u v ≥ 0`. -/
theorem cumDemand_nonneg {T : ℕ} {d : Fin T → ℝ} (hd : ∀ j, 0 ≤ d j) (u v : ℕ) :
    0 ≤ cumDemand d u v := by
  refine Finset.sum_nonneg ?_
  intro k _
  split_ifs with h
  · exact hd ⟨k, h⟩
  · exact le_rfl

/-- Nonnegative demands imply monotonicity of `cumDemand d u ·` in the right endpoint. -/
theorem cumDemand_mono_right {T : ℕ} {d : Fin T → ℝ} (hd : ∀ j, 0 ≤ d j)
    {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    cumDemand d u v ≤ cumDemand d u w := by
  rw [← cumDemand_add d huv hvw]
  linarith [cumDemand_nonneg hd v w]

/-- Nonnegative demands imply antitonicity of `cumDemand d · w` in the left endpoint. -/
theorem cumDemand_anti_left {T : ℕ} {d : Fin T → ℝ} (hd : ∀ j, 0 ≤ d j)
    {u₁ u₂ w : ℕ} (hu : u₁ ≤ u₂) (hw : u₂ ≤ w) :
    cumDemand d u₂ w ≤ cumDemand d u₁ w := by
  rw [← cumDemand_add d hu hw]
  linarith [cumDemand_nonneg hd u₁ u₂]

/-- Inventory level `I_k` after periods `0, ..., k - 1` (`0 ≤ k ≤ T`), defined recursively from
`I_0 = 0` and `I_{j+1} = I_j + X_j - d_j` (Eq. (2)–(3) of `arXiv:2403.16314`). -/
def inventory {T : ℕ} (d X : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 0 k, if h : j < T then X ⟨j, h⟩ - d ⟨j, h⟩ else 0

/-- Initial inventory is `I_0 = 0`. -/
@[simp]
theorem inventory_zero {T : ℕ} (d X : Fin T → ℝ) : inventory d X 0 = 0 := by
  simp [inventory]

/-- Inventory balance recurrence `I_{j+1} = I_j + X_j - d_j` for `j < T` (Eq. (2)). -/
theorem inventory_succ {T : ℕ} (d X : Fin T → ℝ) {j : ℕ} (hj : j < T) :
    inventory d X (j + 1) = inventory d X j + X ⟨j, hj⟩ - d ⟨j, hj⟩ := by
  simp only [inventory]
  rw [Finset.sum_Ico_succ_top (Nat.zero_le j)]
  simp only [hj, ↓reduceDIte]
  ring

/-- Inventory difference across a sub-horizon `[u, v)`. -/
theorem inventory_sub {T : ℕ} (d X : Fin T → ℝ) {u v : ℕ} (huv : u ≤ v) :
    inventory d X v - inventory d X u =
      (∑ k ∈ Finset.Ico u v, if h : k < T then X ⟨k, h⟩ else 0) - cumDemand d u v := by
  simp only [inventory, cumDemand]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le u) huv, add_sub_cancel_left]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  split_ifs <;> ring

/-- Terminal inventory `I_T = ∑ X_j - ∑ d_j`. -/
theorem inventory_top {T : ℕ} (d X : Fin T → ℝ) :
    inventory d X T = (∑ j : Fin T, X j) - ∑ j : Fin T, d j := by
  have h := inventory_sub d X (Nat.zero_le T)
  rw [inventory_zero, sub_zero, cumDemand_zero_top] at h
  rw [h, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ if h : k < T then X ⟨k, h⟩ else 0) T]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  simp [j.isLt]

/-- Inventory level expressed as the cumulative sum of `X_j - d_j` over `[0, k)`. -/
theorem inventory_eq_sum {T : ℕ} (d X : Fin T → ℝ) (k : ℕ) :
    inventory d X k = ∑ j ∈ Finset.Ico 0 k, if h : j < T then X ⟨j, h⟩ - d ⟨j, h⟩ else 0 := by
  rfl

/-- Beyond the horizon (`T ≤ k`), `inventory d X (k + 1) = inventory d X k`. -/
theorem inventory_succ_of_le {T : ℕ} (d X : Fin T → ℝ) {k : ℕ} (hk : T ≤ k) :
    inventory d X (k + 1) = inventory d X k := by
  simp only [inventory, Finset.sum_Ico_succ_top (Nat.zero_le k), not_lt.mpr hk, ↓reduceDIte,
    add_zero]

/-- A production schedule `X : Fin T → ℝ` is feasible for constraints (2)–(4) iff `X_j ≥ 0`
for all `j` and `I_T = 0` (equivalently `∑ X_j = ∑ d_j`). -/
structure FeasibleSchedule {T : ℕ} (d : Fin T → ℝ) (X : Fin T → ℝ) : Prop where
  /-- Production quantities are nonnegative (constraint (4)). -/
  nonneg : ∀ j : Fin T, 0 ≤ X j
  /-- Terminal inventory is zero (constraint (3)). -/
  terminal_zero : inventory d X T = 0

/-- Feasibility is equivalent to nonnegativity and total production equaling total demand. -/
theorem feasibleSchedule_iff {T : ℕ} {d X : Fin T → ℝ} :
    FeasibleSchedule d X ↔ (∀ j : Fin T, 0 ≤ X j) ∧ ∑ j : Fin T, X j = ∑ j : Fin T, d j := by
  constructor
  · intro h
    refine ⟨h.nonneg, ?_⟩
    have htop := h.terminal_zero
    rw [inventory_top, sub_eq_zero] at htop
    exact htop
  · intro h
    refine ⟨h.1, ?_⟩
    rw [inventory_top, sub_eq_zero]
    exact h.2

/-- Total real-valued cost `∑_{j=0}^{T-1} (P_j(X_j) + H_j(I_{j+1}))` of a nonnegative schedule `X`
(Eq. (1) of `arXiv:2403.16314`). -/
noncomputable def totalCost {T m : ℕ} (inst : ELSPCInstance T m) (X : Fin T → ℝ) : ℝ :=
  ∑ j : Fin T, (inst.prodCostReal j (X j) + inst.invCost j (inventory inst.demand X (j.val + 1)))

/-- Total cost expanded as the period-wise sum of production and inventory costs. -/
theorem totalCost_eq_sum {T m : ℕ} (inst : ELSPCInstance T m) (X : Fin T → ℝ) :
    totalCost inst X =
      ∑ j : Fin T, (inst.prodCostReal j (X j) +
        inst.invCost j (inventory inst.demand X (j.val + 1))) := by
  rfl

/-- A feasible schedule `X` is optimal for `inst` if its cost is at most that of every other
feasible schedule. -/
structure IsOptimalSchedule {T m : ℕ} (inst : ELSPCInstance T m) (X : Fin T → ℝ) : Prop where
  /-- The schedule is feasible. -/
  feasible : FeasibleSchedule inst.demand X
  /-- Its total cost is minimal among all feasible schedules. -/
  cost_le : ∀ Y : Fin T → ℝ, FeasibleSchedule inst.demand Y → totalCost inst X ≤ totalCost inst Y

/-! ### Regeneration, Production, Breakpoint, and Fractional Periods (Section 4) -/

/-- Index `r ≤ T` is a zero-inventory regeneration point if `I_r = 0` (`r = 0` and `r = T` are
always regeneration points for any feasible schedule). -/
structure IsRegenPoint {T : ℕ} (d X : Fin T → ℝ) (r : ℕ) : Prop where
  /-- Regeneration point is within the horizon `[0, T]`. -/
  le_top : r ≤ T
  /-- Zero inventory at `r`. -/
  inv_zero : inventory d X r = 0

/-- Regeneration points `r < w` are consecutive if `I_r = 0`, `I_w = 0`, and `I_k ≠ 0` for all
strictly intermediate `r < k < w`. -/
structure ConsecutiveRegen {T : ℕ} (d X : Fin T → ℝ) (r w : ℕ) : Prop where
  /-- `r < w`. -/
  lt : r < w
  /-- `w ≤ T`. -/
  le_top : w ≤ T
  /-- `I_r = 0`. -/
  inv_left : inventory d X r = 0
  /-- `I_w = 0`. -/
  inv_right : inventory d X w = 0
  /-- No strictly intermediate regeneration point: `I_k ≠ 0` for `r < k < w`. -/
  inv_ne_zero : ∀ k : ℕ, r < k → k < w → inventory d X k ≠ 0

/-- Period `j` is a production period if `X_j > 0`. -/
def IsProductionPeriod {T : ℕ} (X : Fin T → ℝ) (j : Fin T) : Prop :=
  0 < X j

/-- Period `j` is a `B_τ`-period if `X_j = B_τ` for some `τ ∈ {0, ..., m}`. -/
def IsBreakpointPeriod {T m : ℕ} (B : Breakpoints m) (X : Fin T → ℝ) (j : Fin T) : Prop :=
  ∃ τ : Fin (m + 1), X j = B.val τ

/-- Characterization of `B_τ`-periods. -/
theorem isBreakpointPeriod_iff {T m : ℕ} {B : Breakpoints m} {X : Fin T → ℝ} {j : Fin T} :
    IsBreakpointPeriod B X j ↔ ∃ τ : Fin (m + 1), X j = B.val τ := by
  rfl

/-- Period `j` is a fractional period if `X_j > 0` and `X_j ∉ {B_1, ..., B_m}` (equivalently
`X_j ∉ {B_0, B_1, ..., B_m}` when `X_j ≥ 0`). -/
structure IsFractionalPeriod {T m : ℕ} (B : Breakpoints m) (X : Fin T → ℝ) (j : Fin T) : Prop where
  /-- Production is strictly positive. -/
  pos : 0 < X j
  /-- Production does not equal any breakpoint `B_τ`. -/
  ne_breakpoint : ∀ τ : Fin (m + 1), X j ≠ B.val τ

/-- Every nonnegative period `j` is either a `B_τ`-period or a fractional period. -/
theorem isBreakpointPeriod_or_isFractionalPeriod {T m : ℕ} (B : Breakpoints m) {X : Fin T → ℝ}
    {j : Fin T} (hx : 0 ≤ X j) :
    IsBreakpointPeriod B X j ∨ IsFractionalPeriod B X j := by
  by_cases h : ∃ τ : Fin (m + 1), X j = B.val τ
  · exact Or.inl h
  · push Not at h
    have hne0 : X j ≠ 0 := by rw [← B.val_zero]; exact h 0
    exact Or.inr ⟨lt_of_le_of_ne hx hne0.symm, h⟩

/-- Structural property of Lemma 1 (Swoveland 1975): between any two consecutive regeneration
points `r < w`, there is at most one fractional period in `[r, w)`. -/
structure HasAtMostOneFractionalBetweenRegen {T m : ℕ} (inst : ELSPCInstance T m)
    (X : Fin T → ℝ) : Prop where
  /-- Any two fractional periods between consecutive regeneration points coincide. -/
  unique : ∀ r w : ℕ, ConsecutiveRegen inst.demand X r w →
    ∀ j₁ j₂ : Fin T, r ≤ j₁.val → j₁.val < w → r ≤ j₂.val → j₂.val < w →
      IsFractionalPeriod inst.breakpoints X j₁ →
      IsFractionalPeriod inst.breakpoints X j₂ → j₁ = j₂

/-! ### Production Arrangement Vectors `Π`, `Π_k`, `Π̂'_t`, `Π̃'_t` and Cardinalities -/

/-- A production arrangement vector `n = (n_0, n_1, ..., n_m) ∈ ℕ^{m+1}` recording how many
periods produce quantity `B_τ` for each `τ ∈ {0, ..., m}` (Section 4 of `arXiv:2403.16314`). -/
public abbrev ArrVec (m : ℕ) := Fin (m + 1) → ℕ

/-- Total number of periods represented by arrangement vector `n`: `ν(n) = ∑_{τ=0}^m n_τ`. -/
def nu {m : ℕ} (n : ArrVec m) : ℕ :=
  ∑ τ : Fin (m + 1), n τ

/-- Total production quantity represented by `n`: `ω(n) = ∑_{τ=0}^m n_τ · B_τ`. -/
def omega {m : ℕ} (B : Breakpoints m) (n : ArrVec m) : ℝ :=
  ∑ τ : Fin (m + 1), (n τ : ℝ) * B.val τ

/-- Standard basis arrangement vector `e_τ` with `1` at coordinate `τ` and `0` elsewhere. -/
def basisVec {m : ℕ} (τ : Fin (m + 1)) : ArrVec m :=
  Pi.single τ 1

/-- Expansion of `nu n` as the sum of coordinates. -/
theorem nu_eq_sum {m : ℕ} (n : ArrVec m) : nu n = ∑ τ : Fin (m + 1), n τ := by
  rfl

/-- Expansion of `omega B n` as the weighted sum of coordinates. -/
theorem omega_eq_sum {m : ℕ} (B : Breakpoints m) (n : ArrVec m) :
    omega B n = ∑ τ : Fin (m + 1), (n τ : ℝ) * B.val τ := by
  rfl

/-- `basisVec τ` evaluates to `1` at `τ`. -/
@[simp]
theorem basisVec_self {m : ℕ} (τ : Fin (m + 1)) : basisVec τ τ = 1 := by
  simp [basisVec]

/-- `basisVec τ` evaluates to `0` at `σ ≠ τ`. -/
@[simp]
theorem basisVec_of_ne {m : ℕ} {τ σ : Fin (m + 1)} (h : σ ≠ τ) : basisVec τ σ = 0 := by
  simp [basisVec, Pi.single_eq_of_ne h]

/-- `ν(0) = 0`. -/
@[simp]
theorem nu_zero (m : ℕ) : nu (0 : ArrVec m) = 0 := by
  simp [nu]

/-- `ω(0) = 0`. -/
@[simp]
theorem omega_zero {m : ℕ} (B : Breakpoints m) : omega B 0 = 0 := by
  simp [omega]

/-- `ω(n) ≥ 0` for every arrangement vector `n`. -/
theorem omega_nonneg {m : ℕ} (B : Breakpoints m) (n : ArrVec m) : 0 ≤ omega B n :=
  Finset.sum_nonneg fun τ _ ↦ mul_nonneg (Nat.cast_nonneg _) (B.val_nonneg τ)

/-- `ν(n) = 0` iff `n = 0`. -/
theorem nu_eq_zero_iff {m : ℕ} {n : ArrVec m} : nu n = 0 ↔ n = 0 := by
  simp [nu, Finset.sum_eq_zero_iff, funext_iff]

/-- `ν(e_τ) = 1`. -/
@[simp]
theorem nu_basisVec {m : ℕ} (τ : Fin (m + 1)) : nu (basisVec τ) = 1 := by
  simp [nu, basisVec]

/-- `ω(e_τ) = B_τ`. -/
@[simp]
theorem omega_basisVec {m : ℕ} (B : Breakpoints m) (τ : Fin (m + 1)) :
    omega B (basisVec τ) = B.val τ := by
  unfold omega basisVec
  rw [Finset.sum_eq_single τ]
  · simp
  · intro b _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro h
    exact absurd (Finset.mem_univ τ) h

/-- `ν` is additive. -/
theorem nu_add {m : ℕ} (n₁ n₂ : ArrVec m) : nu (n₁ + n₂) = nu n₁ + nu n₂ := by
  simp [nu, Finset.sum_add_distrib]

/-- `ω` is additive. -/
theorem omega_add {m : ℕ} (B : Breakpoints m) (n₁ n₂ : ArrVec m) :
    omega B (n₁ + n₂) = omega B n₁ + omega B n₂ := by
  simp only [omega, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

/-- `basisVec τ ≤ n` iff `1 ≤ n τ`. -/
theorem basisVec_le_iff {m : ℕ} {τ : Fin (m + 1)} {n : ArrVec m} :
    basisVec τ ≤ n ↔ 1 ≤ n τ := by
  constructor
  · intro h
    have := h τ
    simpa [basisVec] using this
  · intro h i
    by_cases hi : i = τ
    · subst hi; simpa [basisVec] using h
    · simp [basisVec, Pi.single_eq_of_ne hi]

/-- Adding back `basisVec τ` to `n - basisVec τ` recovers `n` when `1 ≤ n τ`. -/
theorem sub_basisVec_add {m : ℕ} {τ : Fin (m + 1)} {n : ArrVec m} (h : 1 ≤ n τ) :
    n - basisVec τ + basisVec τ = n := by
  ext i
  by_cases hi : i = τ
  · subst hi
    simp only [Pi.add_apply, Pi.sub_apply, basisVec, Pi.single_eq_same]
    omega
  · simp [basisVec, Pi.single_eq_of_ne hi]

/-- Subtracting `basisVec τ` from `n + basisVec τ` recovers `n`. -/
@[simp]
theorem add_basisVec_sub {m : ℕ} (n : ArrVec m) (τ : Fin (m + 1)) :
    n + basisVec τ - basisVec τ = n := by
  ext i
  by_cases hi : i = τ
  · subst hi
    simp only [Pi.sub_apply, Pi.add_apply, basisVec, Pi.single_eq_same]
    omega
  · simp [basisVec, Pi.single_eq_of_ne hi]

/-- `ν(n - e_τ) + 1 = ν(n)` when `1 ≤ n τ`. -/
theorem nu_sub_basisVec_add_one {m : ℕ} {τ : Fin (m + 1)} {n : ArrVec m} (h : 1 ≤ n τ) :
    nu (n - basisVec τ) + 1 = nu n := by
  calc nu (n - basisVec τ) + 1
      = nu (n - basisVec τ) + nu (basisVec τ) := by rw [nu_basisVec]
    _ = nu (n - basisVec τ + basisVec τ) := (nu_add _ _).symm
    _ = nu n := by rw [sub_basisVec_add h]

/-- `ω(n - e_τ) + B_τ = ω(n)` when `1 ≤ n τ`. -/
theorem omega_sub_basisVec_add {m : ℕ} (B : Breakpoints m) {τ : Fin (m + 1)} {n : ArrVec m}
    (h : 1 ≤ n τ) : omega B (n - basisVec τ) + B.val τ = omega B n := by
  calc omega B (n - basisVec τ) + B.val τ
      = omega B (n - basisVec τ) + omega B (basisVec τ) := by rw [omega_basisVec]
    _ = omega B (n - basisVec τ + basisVec τ) := (omega_add B _ _).symm
    _ = omega B n := by rw [sub_basisVec_add h]

/-- Each coordinate of `n` is bounded by `ν(n)`. -/
theorem coord_le_nu {m : ℕ} (n : ArrVec m) (τ : Fin (m + 1)) : n τ ≤ nu n :=
  Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ)

/-- Bounding box `{n : ArrVec m | ∀ τ, n τ ≤ k}`. -/
private def arrBox (m k : ℕ) : Finset (ArrVec m) :=
  Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)

/-- `Π_k = {n ∈ ℕ^{m+1} | ν(n) = k}`: all arrangement vectors for `k` periods. -/
def PiK (m k : ℕ) : Finset (ArrVec m) :=
  (arrBox m k).filter fun n ↦ nu n = k

/-- `Π_{≤ k} = {n ∈ ℕ^{m+1} | ν(n) ≤ k}`: all arrangement vectors for at most `k` periods. -/
def PiLe (m k : ℕ) : Finset (ArrVec m) :=
  (arrBox m k).filter fun n ↦ nu n ≤ k

/-- Membership characterization for `PiK m k`. -/
theorem mem_PiK {m k : ℕ} {n : ArrVec m} : n ∈ PiK m k ↔ nu n = k := by
  simp only [PiK, arrBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h τ
  have := coord_le_nu n τ
  omega

/-- Membership characterization for `PiLe m k`. -/
theorem mem_PiLe {m k : ℕ} {n : ArrVec m} : n ∈ PiLe m k ↔ nu n ≤ k := by
  simp only [PiLe, arrBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h τ
  have := coord_le_nu n τ
  omega

/-- `Π_0 = {0}`. -/
@[simp]
theorem PiK_zero (m : ℕ) : PiK m 0 = {0} := by
  ext n
  simp [mem_PiK, nu_eq_zero_iff]

/-- `Π_{≤ 0} = {0}`. -/
@[simp]
theorem PiLe_zero (m : ℕ) : PiLe m 0 = {0} := by
  ext n
  simp [mem_PiLe, nu_eq_zero_iff]

/-- Suffix arrangement set `Π̂'_t = {N | ν(N) ≤ T - 1 - t}` for period `t` (Section 5). -/
def hatPiPrime (T m t : ℕ) : Finset (ArrVec m) :=
  PiLe m (T - 1 - t)

/-- Prefix arrangement set `Π̃'_t = {n | ν(n) ≤ t}` for period `t` (Section 5). -/
def tildePiPrime (m t : ℕ) : Finset (ArrVec m) :=
  PiLe m t

/-- Membership characterization for `hatPiPrime T m t`. -/
theorem mem_hatPiPrime {T m t : ℕ} {N : ArrVec m} :
    N ∈ hatPiPrime T m t ↔ nu N ≤ T - 1 - t :=
  mem_PiLe

/-- Membership characterization for `tildePiPrime m t`. -/
theorem mem_tildePiPrime {m t : ℕ} {n : ArrVec m} :
    n ∈ tildePiPrime m t ↔ nu n ≤ t :=
  mem_PiLe

/-- `hatPiPrime T m (T - 1) = {0}` when `1 ≤ T`. -/
theorem hatPiPrime_last {T m : ℕ} : hatPiPrime T m (T - 1) = {0} := by
  simp [hatPiPrime]

/-- `tildePiPrime m 0 = {0}`. -/
@[simp]
theorem tildePiPrime_zero (m : ℕ) : tildePiPrime m 0 = {0} := by
  simp [tildePiPrime]

/-- Exact stars-and-bars cardinality `|Π_k| = choose (k + m) m`. -/
theorem card_PiK (m k : ℕ) : (PiK m k).card = Nat.choose (k + m) m := by
  induction m generalizing k with
  | zero =>
    have h1 : PiK 0 k = {fun _ ↦ k} := by
      ext n
      simp only [mem_PiK, Finset.mem_singleton, nu]
      rw [Fin.sum_univ_one]
      constructor
      · intro h; ext i; fin_cases i; exact h
      · intro h; subst h; rfl
    rw [h1, Finset.card_singleton, Nat.choose_zero_right]
  | succ m ih =>
    let f : ℕ → Finset (ArrVec (m + 1)) := fun i ↦
      (PiK m (k - i)).image fun v ↦ Fin.snoc v i
    have hsplit : PiK (m + 1) k = (Finset.range (k + 1)).biUnion f := by
      ext n
      simp only [f, mem_PiK, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hn
        have hlast : n (Fin.last (m + 1)) ≤ k := by
          rw [← hn]; exact coord_le_nu n (Fin.last (m + 1))
        refine ⟨n (Fin.last (m + 1)), by omega, Fin.init n, ?_, Fin.snoc_init_self n⟩
        have hsum : nu n = nu (Fin.init n) + n (Fin.last (m + 1)) := by
          unfold nu
          rw [Fin.sum_univ_castSucc]
          rfl
        omega
      · rintro ⟨i, hi, v, hv, rfl⟩
        have hsum : nu (Fin.snoc v i) = nu v + i := by
          unfold nu
          rw [Fin.sum_univ_castSucc]
          simp
        omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) f := by
      intro i₁ _ i₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rcases Finset.mem_image.mp hx₁ with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨v₂, _, heq⟩
        have := congr_fun heq (Fin.last (m + 1))
        simp at this
        exact hne this.symm
    rw [hsplit, Finset.card_biUnion hdisj]
    calc ∑ i ∈ Finset.range (k + 1), (f i).card
        = ∑ i ∈ Finset.range (k + 1), (PiK m (k - i)).card := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ ?_
            intro v₁ v₂ h
            ext j
            have := congr_fun h j.castSucc
            simpa using this
      _ = ∑ i ∈ Finset.range (k + 1), Nat.choose ((k - i) + m) m := by
            refine Finset.sum_congr rfl fun i _ ↦ ih (k - i)
      _ = ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m := by
            rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (j + m) m) (k + 1)]
            rfl
      _ = Nat.choose (k + (m + 1)) (m + 1) := by
            simpa [Nat.add_assoc] using Nat.sum_range_add_choose k m

/-- Exact cardinality `|Π_{≤ k}| = choose (k + m + 1) (m + 1)`. -/
theorem card_PiLe (m k : ℕ) : (PiLe m k).card = Nat.choose (k + m + 1) (m + 1) := by
  have hsplit : PiLe m k = (Finset.range (k + 1)).biUnion (PiK m) := by
    ext n
    simp only [mem_PiLe, Finset.mem_biUnion, Finset.mem_range, mem_PiK]
    exact ⟨fun h ↦ ⟨nu n, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, h⟩ ↦ h ▸ Nat.lt_succ_iff.mp hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) (PiK m) := by
    intro i₁ _ i₂ _ hne
    exact Finset.disjoint_left.mpr fun n hn₁ hn₂ ↦
      hne ((mem_PiK.mp hn₁).symm.trans (mem_PiK.mp hn₂))
  rw [hsplit, Finset.card_biUnion hdisj]
  calc ∑ i ∈ Finset.range (k + 1), (PiK m i).card
      = ∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m :=
          Finset.sum_congr rfl fun i _ ↦ card_PiK m i
    _ = Nat.choose (k + m + 1) (m + 1) := Nat.sum_range_add_choose k m

/-- Elementary polynomial upper bound `choose (k + m) m ≤ (k + 1) ^ m`. -/
theorem choose_add_le_pow (k m : ℕ) : Nat.choose (k + m) m ≤ (k + 1) ^ m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hstep : Nat.choose (k + (m + 1)) (m + 1) =
        ∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m := by
      simpa [Nat.add_assoc] using (Nat.sum_range_add_choose k m).symm
    rw [hstep]
    calc ∑ i ∈ Finset.range (k + 1), Nat.choose (i + m) m
        ≤ ∑ i ∈ Finset.range (k + 1), (i + 1) ^ m :=
          Finset.sum_le_sum fun i _ ↦ ih i
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (k + 1) ^ m :=
          Finset.sum_le_sum fun i hi ↦ Nat.pow_le_pow_left
            (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) m
      _ = (k + 1) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ']

/-- Polynomial upper bound `|Π_k| ≤ (k + 1) ^ m`. -/
theorem card_PiK_le (m k : ℕ) : (PiK m k).card ≤ (k + 1) ^ m := by
  rw [card_PiK]
  exact choose_add_le_pow k m

/-- Polynomial upper bound `|Π_{≤ k}| ≤ (k + 1) ^ (m + 1)`. -/
theorem card_PiLe_le (m k : ℕ) : (PiLe m k).card ≤ (k + 1) ^ (m + 1) := by
  rw [card_PiLe, Nat.add_assoc]
  exact choose_add_le_pow k (m + 1)

/-- Polynomial upper bound `|Π̂'_t| ≤ (T + 1) ^ (m + 1)`. -/
theorem card_hatPiPrime_le (T m t : ℕ) : (hatPiPrime T m t).card ≤ (T + 1) ^ (m + 1) :=
  (card_PiLe_le m (T - 1 - t)).trans
    (Nat.pow_le_pow_left (by omega) (m + 1))

/-- Polynomial upper bound `|Π̃'_t| ≤ (T + 1) ^ (m + 1)` for `t ≤ T`. -/
theorem card_tildePiPrime_le {T m t : ℕ} (ht : t ≤ T) :
    (tildePiPrime m t).card ≤ (T + 1) ^ (m + 1) :=
  (card_PiLe_le m t).trans (Nat.pow_le_pow_left (by omega) (m + 1))

end Papers.arxiv_2403_16314
