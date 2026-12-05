module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Piccioli, "Computing an Aircraft's
   Gliding Range and Minimal Return Altitude in Presence of Obstacles and Wind",
   arXiv:2407.18056 (v1), https://arxiv.org/abs/2407.18056v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Eikonal.Basic
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Papers.arxiv_2407_18056.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Marching Eikonal Algorithms for GRRP and MRAP

Discrete four-neighbor grid Fast Marching algorithms and upwind eikonal stencil theory from
`arXiv:2407.18056v1` (*Computing an Aircraft's Gliding Range and Minimal Return Altitude in
Presence of Obstacles and Wind* by Giovanni Piccioli), proved under standard Lean axioms.

## Main declarations
- `GridNeighbors`, `evalGridVal`, `gridNeighborList`, `gridNeighborSet`, `IsSymmetricGrid`
- `eikonalStencilReal`, `eikonalStencil`, `eikonalUpdate`, `eikonalStencil_coe_coe`,
  `eikonalStencilReal_upwind_iff`, `eikonalStencil_axis_exact`,
  `norm_vec2_diag_lt_eikonalStencilReal`
- `FMMState`, `selectMinConsidered`, `glikonalGInit`, `glikonalGPartialInit`, `glikonalGStep`,
  `glikonalGNoWind`, `glikonalG_considered_eq_empty`, `glikonalGNoWind_obstacle_clearance`
- `glikonalMInit`, `glikonalMStep`, `glikonalM`, `glikonalM_considered_eq_empty`, `glikonalM_self`,
  `elevation_le_glikonalM`, `glikonalM_ne_top_and_mem_known_of_reachable`,
  `glikonalMStep_selectMinConsidered_le`, `glikonalM_selectMinConsidered_le`

## Source correspondence
`apssamp.tex` Section III, Appendix C (`app:algos_GRRP`, `alg:Glikonal_G_nowind`,
`alg:EikonalUpdate`), Appendix D (`app:altitude_loss_turns`), Appendix E (`app:algo_mrap`,
`alg:Glikonal_M_nowind`), and Appendix G (`app:error_algo`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2407_18056

open PaperLib

/-! ### Grid Adjacency and Boundary Sentinel Evaluation -/

/-- Four-neighbor grid adjacency (`0` = up, `1` = right, `2` = down, `3` = left; `none` = `-1`). -/
abbrev GridNeighbors (n : ℕ) : Type := Fin n → Fin 4 → Option (Fin n)
/-- Evaluates a grid array `U` at an optional index, returning `⊤` on `none`. -/
def evalGridVal {n : ℕ} (U : Fin n → WithTop ℝ) : Option (Fin n) → WithTop ℝ
  | none => ⊤ | some k => U k
/-- Explicit `match` unfolding `evalGridVal`. -/
theorem evalGridVal_def {n : ℕ} (U : Fin n → WithTop ℝ) (o : Option (Fin n)) :
    evalGridVal U o = match o with | none => ⊤ | some k => U k := by rfl
/-- Boundary sentinel evaluation returns `⊤`. -/
@[simp] theorem evalGridVal_none {n : ℕ} (U : Fin n → WithTop ℝ) : evalGridVal U none = ⊤ := by rfl
/-- Interior neighbor evaluation returns `U k`. -/
@[simp] theorem evalGridVal_some {n : ℕ} (U : Fin n → WithTop ℝ) (k : Fin n) :
    evalGridVal U (some k) = U k := by rfl
private lemma evalGridVal_mono {n : ℕ} {U₁ U₂ : Fin n → WithTop ℝ} (hU : ∀ k, U₁ k ≤ U₂ k) :
    ∀ o : Option (Fin n), evalGridVal U₁ o ≤ evalGridVal U₂ o
  | none => le_rfl | some k => hU k

/-- Present grid neighbors of `i` in cardinal order (up, right, down, left). -/
def gridNeighborList {n : ℕ} (N : GridNeighbors n) (i : Fin n) : List (Fin n) :=
  ([0, 1, 2, 3] : List (Fin 4)).filterMap (N i)
/-- Explicit `filterMap` formula for `gridNeighborList`. -/
theorem gridNeighborList_def {n : ℕ} (N : GridNeighbors n) (i : Fin n) :
    gridNeighborList N i = ([0, 1, 2, 3] : List (Fin 4)).filterMap (N i) := by rfl
/-- Membership in `gridNeighborList N i` iff `j` occurs in one of the four cardinal slots. -/
@[simp] theorem mem_gridNeighborList_iff {n : ℕ} (N : GridNeighbors n) (i j : Fin n) :
    j ∈ gridNeighborList N i ↔ ∃ d : Fin 4, N i d = some j := by
  rw [gridNeighborList_def, List.mem_filterMap]
  exact ⟨fun ⟨d, _, hd⟩ ↦ ⟨d, hd⟩, fun ⟨d, hd⟩ ↦ ⟨d, by fin_cases d <;> simp, hd⟩⟩

/-- Finite set of present grid neighbors of node `i`. -/
def gridNeighborSet {n : ℕ} (N : GridNeighbors n) (i : Fin n) : Finset (Fin n) :=
  (gridNeighborList N i).toFinset
/-- Explicit `toFinset` formula for `gridNeighborSet`. -/
theorem gridNeighborSet_def {n : ℕ} (N : GridNeighbors n) (i : Fin n) :
    gridNeighborSet N i = (gridNeighborList N i).toFinset := by rfl
/-- Membership in `gridNeighborSet N i` iff `j` occurs in one of the four cardinal slots. -/
@[simp] theorem mem_gridNeighborSet_iff {n : ℕ} (N : GridNeighbors n) (i j : Fin n) :
    j ∈ gridNeighborSet N i ↔ ∃ d : Fin 4, N i d = some j := by
  rw [gridNeighborSet_def, List.mem_toFinset, mem_gridNeighborList_iff]

/-- Undirected symmetry of a grid adjacency table: $j \in N(i) \iff i \in N(j)$. -/
def IsSymmetricGrid {n : ℕ} (N : GridNeighbors n) : Prop :=
  ∀ i j, j ∈ gridNeighborSet N i ↔ i ∈ gridNeighborSet N j
/-- Explicit formula unfolding `IsSymmetricGrid`. -/
theorem isSymmetricGrid_def {n : ℕ} (N : GridNeighbors n) :
    IsSymmetricGrid N = ∀ i j, j ∈ gridNeighborSet N i ↔ i ∈ gridNeighborSet N j := by rfl
/-- Characterization of `IsSymmetricGrid` by symmetric membership in `gridNeighborSet`. -/
@[simp] theorem isSymmetricGrid_iff {n : ℕ} (N : GridNeighbors n) :
    IsSymmetricGrid N ↔ ∀ i j, j ∈ gridNeighborSet N i ↔ i ∈ gridNeighborSet N j := by rfl

/-! ### Discrete Upwind Eikonal Stencil and Properties -/

/-- Real-valued discrete upwind eikonal stencil (Algorithm 2 closed form) solving
$\max(u - u_x, 0)^2 + \max(u - u_y, 0)^2 = (h / g)^2$. -/
noncomputable def eikonalStencilReal (h g ux uy : ℝ) : ℝ :=
  if |ux - uy| ≤ h / g then (ux + uy + √(2 * (h / g) ^ 2 - (ux - uy) ^ 2)) / 2
  else min ux uy + h / g
/-- Explicit `if`-expression unfolding `eikonalStencilReal`. -/
theorem eikonalStencilReal_def (h g ux uy : ℝ) : eikonalStencilReal h g ux uy =
    if |ux - uy| ≤ h / g then (ux + uy + √(2 * (h / g) ^ 2 - (ux - uy) ^ 2)) / 2
    else min ux uy + h / g := by rfl

/-- Extended 2D uniform-grid upwind eikonal stencil on `WithTop ℝ`, specialized from
`NumericalAnalysis.godunovLocal` with isotropic spacing `![h, h]`. -/
noncomputable def eikonalStencil (h g : ℝ) (ux uy : WithTop ℝ) : WithTop ℝ :=
  NumericalAnalysis.godunovLocal ![h, h] ![ux, uy] g
/-- Explicit `NumericalAnalysis.godunovLocal` formula unfolding `eikonalStencil`. -/
theorem eikonalStencil_def (h g : ℝ) (ux uy : WithTop ℝ) :
    eikonalStencil h g ux uy = NumericalAnalysis.godunovLocal ![h, h] ![ux, uy] g := by rfl

private lemma fin2_step_pos {h : ℝ} (hh : 0 < h) : ∀ ν : Fin 2, 0 < ![h, h] ν := by
  intro ν; fin_cases ν <;> exact hh

private lemma godunovUpwindSum_fin2_coe {h g rx ry u : ℝ} (hh : 0 < h) :
    NumericalAnalysis.godunovUpwindSum ![h, h] ![(rx : WithTop ℝ), (ry : WithTop ℝ)] u =
        (1 / g) ^ 2 ↔
      max (u - rx) 0 ^ 2 + max (u - ry) 0 ^ 2 = (h / g) ^ 2 := by
  rw [NumericalAnalysis.godunovUpwindSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NumericalAnalysis.withTopPosDiff_coe]
  have h0 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  rw [div_pow, div_pow, ← add_div, div_eq_iff h0, div_pow, one_pow]
  simp only [show (1 / g ^ 2) * h ^ 2 = (h / g) ^ 2 by ring]

private lemma eikonalStencilReal_upwind_eq {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (rx ry : ℝ) :
    max (eikonalStencilReal h g rx ry - rx) 0 ^ 2 +
        max (eikonalStencilReal h g rx ry - ry) 0 ^ 2 = (h / g) ^ 2 := by
  have hq : 0 < h / g := div_pos hh hg
  rw [eikonalStencilReal_def]
  by_cases hab : |rx - ry| ≤ h / g
  · simp only [hab, ↓reduceIte]
    set Δ := 2 * (h / g) ^ 2 - (rx - ry) ^ 2
    have hd_pos : 0 < Δ := by
      have hsq := mul_self_le_mul_self (abs_nonneg (rx - ry)) hab
      nlinarith [sq_abs (rx - ry)]
    have hs : |rx - ry| ≤ √Δ := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
      nlinarith [mul_self_le_mul_self (abs_nonneg (rx - ry)) hab, sq_abs (rx - ry)]
    have h1 : rx - ry ≤ √Δ := le_trans (le_abs_self _) hs
    have h2 : ry - rx ≤ √Δ := by rw [← neg_sub]; exact le_trans (neg_le_abs _) hs
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith [Real.sq_sqrt hd_pos.le]
  · simp only [hab, ↓reduceIte]
    have hgt : h / g < |rx - ry| := lt_of_not_ge hab
    rcases le_total rx ry with hle | hle
    · rw [min_eq_left hle]
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hgt
      rw [add_sub_cancel_left, max_eq_left hq.le, max_eq_right (by linarith)]; ring
    · rw [min_eq_right hle]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgt
      rw [add_sub_cancel_left, max_eq_right (by linarith), max_eq_left hq.le]; ring

/-- Under `h > 0` and `g > 0`, `eikonalStencil` on two finite axis minima agrees with Algorithm 2's
closed form `eikonalStencilReal`. -/
theorem eikonalStencil_coe_coe {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (rx ry : ℝ) :
    eikonalStencil h g (rx : WithTop ℝ) (ry : WithTop ℝ) =
      (eikonalStencilReal h g rx ry : WithTop ℝ) := by
  rw [eikonalStencil_def, NumericalAnalysis.godunovLocal_eq_coe_iff_sum (fin2_step_pos hh) hg,
    godunovUpwindSum_fin2_coe hh]
  exact eikonalStencilReal_upwind_eq hh hg rx ry

/-- Symmetry of `eikonalStencil` derived from `NumericalAnalysis.godunovLocal_comp_equiv`. -/
theorem eikonalStencil_comm (h g : ℝ) (ux uy : WithTop ℝ) :
    eikonalStencil h g ux uy = eikonalStencil h g uy ux := by
  rw [eikonalStencil_def, eikonalStencil_def]
  have hΔ : (![h, h] ∘ Equiv.swap (0 : Fin 2) 1) = ![h, h] := by
    ext ν; fin_cases ν <;> rfl
  have hm : (![uy, ux] ∘ Equiv.swap (0 : Fin 2) 1) = ![ux, uy] := by
    ext ν; fin_cases ν <;> rfl
  conv_rhs => rw [← NumericalAnalysis.godunovLocal_comp_equiv (σ := Equiv.swap (0 : Fin 2) 1),
    hΔ, hm]

/-- Symmetry of `eikonalStencilReal` in horizontal and vertical neighbor values. -/
theorem eikonalStencilReal_comm (h g ux uy : ℝ) :
    eikonalStencilReal h g ux uy = eikonalStencilReal h g uy ux := by
  rw [eikonalStencilReal_def, eikonalStencilReal_def, abs_sub_comm ux uy, min_comm ux uy]
  split_ifs; · rw [show (ux - uy) ^ 2 = (uy - ux) ^ 2 by ring]; ring
  · rfl

/-- Evaluation of `eikonalStencil` when only the horizontal minimum is finite (`h > 0`,
`g > 0`). -/
theorem eikonalStencil_coe_top {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (rx : ℝ) :
    eikonalStencil h g (rx : WithTop ℝ) ⊤ = ((rx + h / g : ℝ) : WithTop ℝ) := by
  rw [eikonalStencil_def, NumericalAnalysis.godunovLocal_eq_coe_iff_sum (fin2_step_pos hh) hg,
    NumericalAnalysis.godunovUpwindSum_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NumericalAnalysis.withTopPosDiff_top,
    NumericalAnalysis.withTopPosDiff_coe, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hq : 0 ≤ h / g := (div_pos hh hg).le
  rw [add_sub_cancel_left, max_eq_left hq, div_right_comm, div_self hh.ne']

/-- Evaluation of `eikonalStencil` when only the vertical minimum is finite (`h > 0`, `g > 0`). -/
theorem eikonalStencil_top_coe {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ry : ℝ) :
    eikonalStencil h g ⊤ (ry : WithTop ℝ) = ((ry + h / g : ℝ) : WithTop ℝ) := by
  rw [eikonalStencil_comm, eikonalStencil_coe_top hh hg ry]

/-- Evaluation of `eikonalStencil` when both axis minima are `⊤`. -/
@[simp] theorem eikonalStencil_top_top (h g : ℝ) : eikonalStencil h g ⊤ ⊤ = ⊤ := by
  rw [eikonalStencil_def, show ![(⊤ : WithTop ℝ), (⊤ : WithTop ℝ)] = fun _ ↦ ⊤ from by
    ext ν; fin_cases ν <;> rfl]
  exact NumericalAnalysis.godunovLocal_const_top ![h, h] g

/-- Under `h > 0` and `g > 0`, `eikonalStencil` returns `⊤` iff both axis minima are `⊤`. -/
theorem eikonalStencil_eq_top_iff {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ux uy : WithTop ℝ) :
    eikonalStencil h g ux uy = ⊤ ↔ ux = ⊤ ∧ uy = ⊤ := by
  rw [eikonalStencil_def, NumericalAnalysis.godunovLocal_eq_top_iff (fin2_step_pos hh) hg,
    Fin.forall_fin_two]
  rfl

/-- Discrete eikonal update at grid node `j` from right/left (`1`, `3`) and up/down (`0`, `2`),
delegating to `NumericalAnalysis.godunovLocal` via `eikonalStencil`. -/
noncomputable def eikonalUpdate {n : ℕ} (U : Fin n → WithTop ℝ) (j : Fin n) (h g : ℝ)
    (N : GridNeighbors n) : WithTop ℝ :=
  eikonalStencil h g (min (evalGridVal U (N j 1)) (evalGridVal U (N j 3)))
    (min (evalGridVal U (N j 0)) (evalGridVal U (N j 2)))
/-- Explicit formula unfolding `eikonalUpdate`. -/
theorem eikonalUpdate_def {n : ℕ} (U : Fin n → WithTop ℝ) (j : Fin n) (h g : ℝ)
    (N : GridNeighbors n) : eikonalUpdate U j h g N = eikonalStencil h g
      (min (evalGridVal U (N j 1)) (evalGridVal U (N j 3)))
      (min (evalGridVal U (N j 0)) (evalGridVal U (N j 2))) := by rfl

/-- Unified Rouy-Tourin / Sethian upwind characterization of `eikonalStencilReal`. -/
theorem eikonalStencilReal_upwind_iff {h g ux uy u : ℝ} (hh : 0 < h) (hg : 0 < g) :
    max (u - ux) 0 ^ 2 + max (u - uy) 0 ^ 2 = (h / g) ^ 2 ↔
      u = eikonalStencilReal h g ux uy := by
  rw [← godunovUpwindSum_fin2_coe hh,
    ← NumericalAnalysis.godunovLocal_eq_coe_iff_sum (fin2_step_pos hh) hg,
    ← eikonalStencil_def, eikonalStencil_coe_coe hh hg, WithTop.coe_inj, eq_comm]

/-- Discriminant lower bound and positivity in the quadratic regime $|u_x - u_y| \le h / g$. -/
theorem eikonalStencilReal_discriminant_pos {h g ux uy : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hab : |ux - uy| ≤ h / g) :
    (h / g) ^ 2 ≤ 2 * (h / g) ^ 2 - (ux - uy) ^ 2 ∧ 0 < 2 * (h / g) ^ 2 - (ux - uy) ^ 2 := by
  have hq : 0 < h / g := div_pos hh hg
  have hsq := mul_self_le_mul_self (abs_nonneg (ux - uy)) hab
  exact ⟨by nlinarith [sq_abs (ux - uy)], by nlinarith [sq_abs (ux - uy)]⟩

/-- For $|u_x - u_y| \le h / g$, `eikonalStencilReal` is the unique root $u \ge \max(u_x, u_y)$ of
$(u - u_x)^2 + (u - u_y)^2 = (h / g)^2$. -/
theorem eikonalStencilReal_quadratic_iff {h g ux uy u : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hab : |ux - uy| ≤ h / g) : u = eikonalStencilReal h g ux uy ↔
      max ux uy ≤ u ∧ (u - ux) ^ 2 + (u - uy) ^ 2 = (h / g) ^ 2 := by
  obtain ⟨_, hd_pos⟩ := eikonalStencilReal_discriminant_pos hh hg hab
  refine ⟨?_, fun ⟨hmax, hquad⟩ ↦ ?_⟩
  · rintro rfl; rw [eikonalStencilReal_def]; simp only [hab, ↓reduceIte]
    set Δ := 2 * (h / g) ^ 2 - (ux - uy) ^ 2
    have hs : |ux - uy| ≤ √Δ := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
      nlinarith [mul_self_le_mul_self (abs_nonneg (ux - uy)) hab, sq_abs (ux - uy)]
    have h1 := le_trans (le_abs_self _) hs
    have h2 : uy - ux ≤ √Δ := by rw [← neg_sub]; exact le_trans (neg_le_abs _) hs
    exact ⟨max_le (by linarith) (by linarith), by nlinarith [Real.sq_sqrt hd_pos.le]⟩
  · rw [← eikonalStencilReal_upwind_iff hh hg]
    have hux := le_trans (le_max_left _ _) hmax; have huy := le_trans (le_max_right _ _) hmax
    rwa [max_eq_left (sub_nonneg.mpr hux), max_eq_left (sub_nonneg.mpr huy)]

/-- For $h / g < |u_x - u_y|$, the quadratic equation admits no root $u \ge \max(u_x, u_y)$. -/
theorem eikonalStencilReal_no_quadratic_of_gt {h g ux uy : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hgt : h / g < |ux - uy|) :
    ¬ ∃ u : ℝ, max ux uy ≤ u ∧ (u - ux) ^ 2 + (u - uy) ^ 2 = (h / g) ^ 2 := by
  rintro ⟨u, hmax, hquad⟩; have hq := div_pos hh hg
  have hux := le_trans (le_max_left _ _) hmax; have huy := le_trans (le_max_right _ _) hmax
  rcases le_total ux uy with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hgt; nlinarith [sq_nonneg (u - uy)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgt; nlinarith [sq_nonneg (u - ux)]

/-- Strict causality of `eikonalStencilReal` derived from
`NumericalAnalysis.inf_lt_godunovLocal`. -/
theorem min_lt_eikonalStencilReal {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ux uy : ℝ) :
    min ux uy < eikonalStencilReal h g ux uy := by
  have hinf := NumericalAnalysis.inf_lt_godunovLocal (fin2_step_pos hh) hg
    (m := ![(ux : WithTop ℝ), (uy : WithTop ℝ)]) ⟨0, by simp⟩
  rw [← eikonalStencil_def, eikonalStencil_coe_coe hh hg] at hinf
  have hle : (min ux uy : WithTop ℝ) ≤ Finset.univ.inf ![(ux : WithTop ℝ), (uy : WithTop ℝ)] :=
    Finset.le_inf fun ν _ ↦ by
      fin_cases ν
      · exact WithTop.coe_le_coe.mpr (min_le_left _ _)
      · exact WithTop.coe_le_coe.mpr (min_le_right _ _)
  exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt hle hinf)

/-- One-dimensional upper bound on `eikonalStencil` derived from
`NumericalAnalysis.godunovLocal_le_add_step`. -/
theorem eikonalStencil_le_min_add {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ux uy : WithTop ℝ) :
    eikonalStencil h g ux uy ≤ min ux uy + ((h / g : ℝ) : WithTop ℝ) := by
  cases ux with
  | top => cases uy with
    | top => simp
    | coe ry =>
      rw [eikonalStencil_top_coe hh hg, min_top_left, ← WithTop.coe_add]
  | coe rx => cases uy with
    | top =>
      rw [eikonalStencil_coe_top hh hg, min_top_right, ← WithTop.coe_add]
    | coe ry =>
      rw [eikonalStencil_def, ← WithTop.coe_min, ← WithTop.coe_add]
      rcases le_total rx ry with hle | hle
      · rw [min_eq_left hle]
        exact NumericalAnalysis.godunovLocal_le_add_step (fin2_step_pos hh) hg 0 rfl
      · rw [min_eq_right hle]
        exact NumericalAnalysis.godunovLocal_le_add_step (fin2_step_pos hh) hg 1 rfl

/-- One-dimensional upper bound $\tilde u \le \min(u_x, u_y) + h / g$ on `eikonalStencilReal`. -/
theorem eikonalStencilReal_le_min_add {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ux uy : ℝ) :
    eikonalStencilReal h g ux uy ≤ min ux uy + h / g := by
  have hle := eikonalStencil_le_min_add hh hg (ux : WithTop ℝ) (uy : WithTop ℝ)
  rwa [eikonalStencil_coe_coe hh hg, ← WithTop.coe_min, ← WithTop.coe_add,
    WithTop.coe_le_coe] at hle

/-- Monotonicity of `eikonalStencil` on `WithTop ℝ` derived from
`NumericalAnalysis.godunovLocal_mono`. -/
theorem eikonalStencil_mono {h g : ℝ} (hh : 0 < h) (hg : 0 < g)
    {ux₁ ux₂ uy₁ uy₂ : WithTop ℝ} (hx : ux₁ ≤ ux₂) (hy : uy₁ ≤ uy₂) :
    eikonalStencil h g ux₁ uy₁ ≤ eikonalStencil h g ux₂ uy₂ := by
  rw [eikonalStencil_def, eikonalStencil_def]
  exact NumericalAnalysis.godunovLocal_mono (fin2_step_pos hh) hg fun ν ↦ by
    fin_cases ν; exacts [hx, hy]

/-- Monotonicity of `eikonalStencilReal` in both axis neighbor values. -/
theorem eikonalStencilReal_mono {h g ux₁ ux₂ uy₁ uy₂ : ℝ} (hh : 0 < h) (hg : 0 < g)
    (hx : ux₁ ≤ ux₂) (hy : uy₁ ≤ uy₂) :
    eikonalStencilReal h g ux₁ uy₁ ≤ eikonalStencilReal h g ux₂ uy₂ := by
  have hle := eikonalStencil_mono hh hg (WithTop.coe_le_coe.mpr hx) (WithTop.coe_le_coe.mpr hy)
  rwa [eikonalStencil_coe_coe hh hg, eikonalStencil_coe_coe hh hg, WithTop.coe_le_coe] at hle

/-- Monotonicity of `eikonalUpdate` with respect to pointwise grid inequalities. -/
theorem eikonalUpdate_mono {n : ℕ} {h g : ℝ} {U₁ U₂ : Fin n → WithTop ℝ} (hh : 0 < h) (hg : 0 < g)
    (hU : ∀ k, U₁ k ≤ U₂ k) (j : Fin n) (N : GridNeighbors n) :
    eikonalUpdate U₁ j h g N ≤ eikonalUpdate U₂ j h g N := by
  rw [eikonalUpdate_def, eikonalUpdate_def]
  exact eikonalStencil_mono hh hg (min_le_min (evalGridVal_mono hU _) (evalGridVal_mono hU _))
    (min_le_min (evalGridVal_mono hU _) (evalGridVal_mono hU _))

/-- Exactness of the one-dimensional eikonal stencil along a coordinate axis (`h > 0`,
`g > 0`). -/
theorem eikonalStencil_axis_exact {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (k : ℝ) :
    eikonalStencil h g ((k * (h / g) : ℝ) : WithTop ℝ) ⊤ =
      (((k + 1) * (h / g) : ℝ) : WithTop ℝ) := by
  rw [eikonalStencil_coe_top hh hg]; congr 1; ring

/-- Closed-form diagonal value of `eikonalStencilReal` at $(1, 1)$ from $u_x = u_y = h / g$. -/
theorem eikonalStencilReal_diag {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    eikonalStencilReal h g (h / g) (h / g) = (1 + 1 / √2) * (h / g) := by
  have hq := div_pos hh hg; have hab : |h / g - h / g| ≤ h / g := by simp [hq.le]
  rw [eikonalStencilReal_def]; simp only [hab, ↓reduceIte]
  rw [sub_self, sq (0 : ℝ), mul_zero, sub_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq hq.le]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : √2 ≠ 0 := by positivity
  field_simp; nlinarith

/-- Conservative overestimation along the $45^\circ$ diagonal over $\sqrt{2}\,(h / g)$. -/
theorem sqrt_two_mul_lt_eikonalStencilReal_diag {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    √2 * (h / g) < eikonalStencilReal h g (h / g) (h / g) := by
  have hq := div_pos hh hg; rw [eikonalStencilReal_diag hh hg]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hne : √2 ≠ 0 := by positivity
  exact mul_lt_mul_of_pos_right (by rw [one_add_div hne, lt_div_iff₀ (by positivity)]; nlinarith) hq

/-- Discrete diagonal stencil strictly overestimates the cone value $\|\mathrm{vec2}(h,h)\|/g$. -/
theorem norm_vec2_diag_lt_eikonalStencilReal {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    ‖vec2 h h‖ / g < eikonalStencilReal h g (h / g) (h / g) := by
  rw [norm_vec2, ← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hh.le,
    mul_div_assoc]
  exact sqrt_two_mul_lt_eikonalStencilReal_diag hh hg

/-! ### Fast Marching State and Deterministic Canonical Argmin -/

/-- Fast Marching state partitioning grid nodes into `known`, `considered`, and far nodes. -/
@[ext] structure FMMState (n : ℕ) where
  /-- Set of accepted grid nodes whose values have been finalized. -/
  known : Finset (Fin n)
  /-- Narrow-band frontier of reached grid nodes awaiting acceptance. -/
  considered : Finset (Fin n)
  /-- Current value array on grid nodes, with `⊤` representing $+\infty$. -/
  val : Fin n → WithTop ℝ

private lemma minimizer_filter_nonempty {n : ℕ} (st : FMMState n) (hne : st.considered.Nonempty) :
    (st.considered.filter (fun j ↦ ∀ k ∈ st.considered, st.val j ≤ st.val k)).Nonempty :=
  let ⟨j, hj, hmin⟩ := Finset.exists_min_image st.considered st.val hne
  ⟨j, Finset.mem_filter.mpr ⟨hj, hmin⟩⟩

/-- Canonical argmin over `st.considered`, selecting the smallest-index minimizer via `min'`. -/
noncomputable def selectMinConsidered {n : ℕ} (st : FMMState n) (hne : st.considered.Nonempty) :
    Fin n := (st.considered.filter (fun j ↦ ∀ k ∈ st.considered, st.val j ≤ st.val k)).min'
  (minimizer_filter_nonempty st hne)
/-- Explicit `Finset.min'` characterization of `selectMinConsidered`. -/
theorem selectMinConsidered_def {n : ℕ} (st : FMMState n) (hne : st.considered.Nonempty) :
    ∃ hmin : (st.considered.filter (fun j ↦ ∀ k ∈ st.considered, st.val j ≤ st.val k)).Nonempty,
      selectMinConsidered st hne =
        (st.considered.filter (fun j ↦ ∀ k ∈ st.considered, st.val j ≤ st.val k)).min' hmin :=
  ⟨minimizer_filter_nonempty st hne, rfl⟩
/-- The canonically selected node belongs to `st.considered`. -/
theorem selectMinConsidered_mem {n : ℕ} (st : FMMState n) (hne : st.considered.Nonempty) :
    selectMinConsidered st hne ∈ st.considered :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minimizer_filter_nonempty st hne))).1
/-- The canonically selected node attains the minimum of `st.val` over `st.considered`. -/
theorem selectMinConsidered_le {n : ℕ} (st : FMMState n) (hne : st.considered.Nonempty) :
    ∀ k ∈ st.considered, st.val (selectMinConsidered st hne) ≤ st.val k :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minimizer_filter_nonempty st hne))).2

private abbrev FoldAcc (n : ℕ) := Finset (Fin n) × (Fin n → WithTop ℝ)
private lemma foldAcc_preserve {n : ℕ} (P : FoldAcc n → Prop)
    (f : FoldAcc n → Fin n → FoldAcc n) (hf : ∀ a b, P a → P (f a b)) :
    ∀ (l : List (Fin n)) (a₀ : FoldAcc n), P a₀ → P (l.foldl f a₀)
  | [], _, ha₀ => ha₀ | b :: l, a₀, ha₀ => foldAcc_preserve P f hf l (f a₀ b) (hf a₀ b ha₀)
private lemma foldAcc_establish {n : ℕ} (Inv Q : FoldAcc n → Prop)
    (f : FoldAcc n → Fin n → FoldAcc n) (j : Fin n)
    (hInv : ∀ a b, Inv a → Inv (f a b)) (hEst : ∀ a, Inv a → Q (f a j))
    (hPres : ∀ a b, Inv a → Q a → Q (f a b)) :
    ∀ (l : List (Fin n)) (a₀ : FoldAcc n), Inv a₀ → j ∈ l → Q (l.foldl f a₀)
  | [], _, _, hj => nomatch hj
  | b :: l, a₀, h₀, hj => by
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact (foldAcc_preserve (fun a ↦ Inv a ∧ Q a) f
        (fun a c ⟨hi, hq⟩ ↦ ⟨hInv a c hi, hPres a c hi hq⟩) l (f a₀ j)
        ⟨hInv a₀ j h₀, hEst a₀ h₀⟩).2
    · exact foldAcc_establish Inv Q f j hInv hEst hPres l (f a₀ b) (hInv a₀ b h₀) hj'

section GenFMM
variable {n : ℕ} (N : GridNeighbors n) (relax : (Fin n → WithTop ℝ) → Fin n → Option (WithTop ℝ))
private noncomputable def fmmGenStep (st : FMMState n) : FMMState n :=
  if hne : st.considered.Nonempty then
    let i := selectMinConsidered st hne
    let known' := insert i st.known
    let res := (gridNeighborList N i).foldl (fun (cv : FoldAcc n) j ↦
      if j ∈ known' then cv else match relax cv.2 j with
        | none => cv | some v => (insert j cv.1, Function.update cv.2 j v))
      (st.considered.erase i, st.val)
    FMMState.mk known' res.1 res.2
  else st
private lemma fmmGenStep_idle {st : FMMState n} (hne : ¬ st.considered.Nonempty) :
    fmmGenStep N relax st = st := by unfold fmmGenStep; simp only [hne, ↓reduceDIte]
private lemma fmmGenStep_disjoint {st : FMMState n} (hd : Disjoint st.known st.considered) :
    Disjoint (fmmGenStep N relax st).known (fmmGenStep N relax st).considered := by
  unfold fmmGenStep; split_ifs with hne
  · refine foldAcc_preserve (fun cv ↦ Disjoint (insert (selectMinConsidered st hne) st.known) cv.1)
      _ (fun cv j hcv ↦ ?_) _ (st.considered.erase _, st.val)
      (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase _ _,
        hd.mono_right (Finset.erase_subset _ _)⟩)
    split_ifs with hj; · exact hcv
    cases relax cv.2 j with
    | none => exact hcv | some v => exact Finset.disjoint_insert_right.mpr ⟨hj, hcv⟩
  · exact hd
private lemma fmmGenStep_iter_disjoint {st₀ : FMMState n} (h₀ : Disjoint st₀.known st₀.considered) :
    ∀ k : ℕ, Disjoint ((fmmGenStep N relax)^[k] st₀).known
      ((fmmGenStep N relax)^[k] st₀).considered
  | 0 => h₀ | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact fmmGenStep_disjoint N relax (fmmGenStep_iter_disjoint h₀ k)
private lemma fmmGenStep_known_card {st : FMMState n} (hne : st.considered.Nonempty)
    (hd : Disjoint st.known st.considered) :
    (fmmGenStep N relax st).known.card = st.known.card + 1 := by
  unfold fmmGenStep; simp only [hne, ↓reduceDIte]
  exact Finset.card_insert_of_notMem (Finset.disjoint_right.mp hd (selectMinConsidered_mem st hne))
private lemma fmmGenStep_empty_or_card {st₀ : FMMState n} (h₀ : Disjoint st₀.known st₀.considered) :
    ∀ k : ℕ, ¬ ((fmmGenStep N relax)^[k] st₀).considered.Nonempty ∨
      k ≤ ((fmmGenStep N relax)^[k] st₀).known.card
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    by_cases hne : ((fmmGenStep N relax)^[k] st₀).considered.Nonempty
    · rcases fmmGenStep_empty_or_card h₀ k with hemp | hle; · exact absurd hne hemp
      · right; rw [fmmGenStep_known_card N relax hne (fmmGenStep_iter_disjoint N relax h₀ k)]; omega
    · left; rwa [fmmGenStep_idle N relax hne]
private lemma fmmGenStep_lt_of_nonempty {st₀ : FMMState n}
    (h₀ : Disjoint st₀.known st₀.considered) {k : ℕ}
    (hne : (((fmmGenStep N relax)^[k] st₀).considered).Nonempty) : k < n := by
  rcases fmmGenStep_empty_or_card N relax h₀ k with hemp | hle; · exact absurd hne hemp
  have hdisj := fmmGenStep_iter_disjoint N relax h₀ k
  have hpos := Finset.Nonempty.card_pos hne
  have hub := (Finset.card_le_univ (((fmmGenStep N relax)^[k] st₀).known ∪
    ((fmmGenStep N relax)^[k] st₀).considered)).trans_eq (Fintype.card_fin n)
  rw [Finset.card_union_of_disjoint hdisj] at hub; omega
private lemma fmmGenStep_considered_eq_empty {st₀ : FMMState n}
    (h₀ : Disjoint st₀.known st₀.considered) : ((fmmGenStep N relax)^[n] st₀).considered = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
    Nat.lt_irrefl n (fmmGenStep_lt_of_nonempty N relax h₀ hne)
private lemma fmmGenStep_known_subset (st : FMMState n) :
    st.known ⊆ (fmmGenStep N relax st).known := by
  unfold fmmGenStep; split_ifs <;> simp [Finset.subset_insert]
private lemma fmmGenStep_val_eq_of_mem_known' {st : FMMState n} {j : Fin n}
    (hj : j ∈ (fmmGenStep N relax st).known) : (fmmGenStep N relax st).val j = st.val j := by
  unfold fmmGenStep at hj ⊢; split_ifs at hj ⊢ with hne
  · exact foldAcc_preserve (fun cv ↦ cv.2 j = st.val j) _ (fun cv k hcv ↦ by
      split_ifs with hk; · exact hcv
      cases relax cv.2 k with
      | none => exact hcv
      | some v => simpa [Function.update_of_ne (fun hm : j = k ↦ hk (hm ▸ hj))] using hcv)
      _ (st.considered.erase _, st.val) rfl
  · rfl
private lemma fmmGenStep_iter_freeze (st : FMMState n) {j : Fin n} (hj : j ∈ st.known) :
    ∀ k : ℕ, st.known ⊆ ((fmmGenStep N relax)^[k] st).known ∧
      ((fmmGenStep N relax)^[k] st).val j = st.val j
  | 0 => ⟨Finset.Subset.refl _, rfl⟩
  | k + 1 => by
    obtain ⟨hs, hv⟩ := fmmGenStep_iter_freeze st hj k; rw [Function.iterate_succ_apply']
    have hs' := Finset.Subset.trans hs (fmmGenStep_known_subset N relax _)
    exact ⟨hs', (fmmGenStep_val_eq_of_mem_known' N relax (hs' hj)).trans hv⟩
private lemma fmmGenStep_val_le (hdec : ∀ U j v, relax U j = some v → v ≤ U j) (st : FMMState n)
    (j : Fin n) : (fmmGenStep N relax st).val j ≤ st.val j := by
  unfold fmmGenStep; split_ifs with hne
  · exact foldAcc_preserve (fun cv ↦ cv.2 j ≤ st.val j) _ (fun cv k hcv ↦ by
      split_ifs with hk; · exact hcv
      cases hr : relax cv.2 k with
      | none => exact hcv
      | some v =>
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]; exact le_trans (hdec _ _ _ hr) hcv
        · simpa [Function.update_of_ne hjk] using hcv) _ (st.considered.erase _, st.val) le_rfl
  · exact le_rfl
private lemma fmmGenStep_preserve_val {P : Fin n → WithTop ℝ → Prop}
    (hpres : ∀ U j v, (∀ m, P m (U m)) → relax U j = some v → P j v) {st₀ : FMMState n}
    (h₀ : ∀ m, P m (st₀.val m)) : ∀ k m, P m (((fmmGenStep N relax)^[k] st₀).val m)
  | 0, m => h₀ m
  | k + 1, m => by
    rw [Function.iterate_succ_apply']; unfold fmmGenStep; split_ifs with hne
    · exact foldAcc_preserve (fun cv ↦ ∀ q, P q (cv.2 q)) _ (fun cv p hcv q ↦ by
        split_ifs with hp; · exact hcv q
        cases hr : relax cv.2 p with
        | none => exact hcv q
        | some v =>
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self]; exact hpres _ _ _ hcv hr
          · simpa [Function.update_of_ne hqp] using hcv q)
        _ (_ , _) (fmmGenStep_preserve_val hpres h₀ k) m
    · exact fmmGenStep_preserve_val hpres h₀ k m
private lemma fmmGenStep_val_selectMin_eq {st₀ : FMMState n}
    (h₀ : Disjoint st₀.known st₀.considered) (k : ℕ)
    (hne : (((fmmGenStep N relax)^[k] st₀).considered).Nonempty) :
    ((fmmGenStep N relax)^[n] st₀).val (selectMinConsidered _ hne) =
      ((fmmGenStep N relax)^[k] st₀).val (selectMinConsidered _ hne) := by
  set st_k := (fmmGenStep N relax)^[k] st₀
  set im := selectMinConsidered st_k hne
  have him_kn : im ∈ (fmmGenStep N relax st_k).known := by
    unfold fmmGenStep; simp only [hne, ↓reduceDIte]; exact Finset.mem_insert_self _ _
  have hlt := fmmGenStep_lt_of_nonempty N relax h₀ hne
  have hn_eq := congr_arg (fun t ↦ ((fmmGenStep N relax)^[t] st₀).val im)
    (Nat.sub_add_cancel (Nat.succ_le_of_lt hlt)).symm
  rw [hn_eq, Function.iterate_add_apply, Function.iterate_succ_apply']
  exact (fmmGenStep_iter_freeze N relax _ him_kn (n - (k + 1))).2.trans
    (fmmGenStep_val_eq_of_mem_known' N relax him_kn)
private lemma fmmGenStep_singleton_self (i₀ : Fin n) (v₀ : WithTop ℝ) :
    ((fmmGenStep N relax)^[n]
      (FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then v₀ else ⊤))).val i₀ = v₀ := by
  set st₀ := FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then v₀ else ⊤)
  have hne : st₀.considered.Nonempty := by simp [st₀]
  have hsel : selectMinConsidered st₀ hne = i₀ :=
    Finset.mem_singleton.mp (selectMinConsidered_mem st₀ hne)
  simpa [st₀, hsel] using fmmGenStep_val_selectMin_eq N relax (st₀ := st₀) (by simp [st₀]) 0 hne
end GenFMM

/-! ### Windless `Glikonal-G` and Partial-Solution Front Extension -/

/-- Initial Fast Marching state for windless `Glikonal-G` from aircraft grid node `i₀`. -/
noncomputable def glikonalGInit {n : ℕ} (i₀ : Fin n) : FMMState n :=
  FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then ((0 : ℝ) : WithTop ℝ) else ⊤)
/-- Explicit record formula unfolding `glikonalGInit`. -/
theorem glikonalGInit_def {n : ℕ} (i₀ : Fin n) : glikonalGInit i₀ =
    FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then ((0 : ℝ) : WithTop ℝ) else ⊤) := by rfl
/-- Initially accepted set of `glikonalGInit` is empty. -/
@[simp] theorem glikonalGInit_known {n : ℕ} (i₀ : Fin n) : (glikonalGInit i₀).known = ∅ := by rfl
/-- Initial frontier set of `glikonalGInit` is `{i₀}`. -/
@[simp] theorem glikonalGInit_considered {n : ℕ} (i₀ : Fin n) :
    (glikonalGInit i₀).considered = {i₀} := by rfl
/-- Initial value array of `glikonalGInit`. -/
@[simp] theorem glikonalGInit_val {n : ℕ} (i₀ i : Fin n) :
    (glikonalGInit i₀).val i = if i = i₀ then ((0 : ℝ) : WithTop ℝ) else ⊤ := by rfl

/-- Initial state for extending a partial lost-altitude solution `U₀` on seed region `S₀`. -/
noncomputable def glikonalGPartialInit {n : ℕ} (S₀ : Finset (Fin n)) (U₀ : Fin n → ℝ) :
    FMMState n := FMMState.mk ∅ S₀ (fun i ↦ if i ∈ S₀ then (U₀ i : WithTop ℝ) else ⊤)
/-- Explicit record formula unfolding `glikonalGPartialInit`. -/
theorem glikonalGPartialInit_def {n : ℕ} (S₀ : Finset (Fin n)) (U₀ : Fin n → ℝ) :
    glikonalGPartialInit S₀ U₀ =
      FMMState.mk ∅ S₀ (fun i ↦ if i ∈ S₀ then (U₀ i : WithTop ℝ) else ⊤) := by rfl
/-- Initially accepted set of `glikonalGPartialInit` is empty. -/
@[simp] theorem glikonalGPartialInit_known {n : ℕ} (S₀ : Finset (Fin n)) (U₀ : Fin n → ℝ) :
    (glikonalGPartialInit S₀ U₀).known = ∅ := by rfl
/-- Initial frontier set of `glikonalGPartialInit` is `S₀`. -/
@[simp] theorem glikonalGPartialInit_considered {n : ℕ} (S₀ : Finset (Fin n)) (U₀ : Fin n → ℝ) :
    (glikonalGPartialInit S₀ U₀).considered = S₀ := by rfl
/-- Initial value array of `glikonalGPartialInit`. -/
@[simp] theorem glikonalGPartialInit_val {n : ℕ} (S₀ : Finset (Fin n)) (U₀ : Fin n → ℝ)
    (i : Fin n) : (glikonalGPartialInit S₀ U₀).val i =
      if i ∈ S₀ then (U₀ i : WithTop ℝ) else ⊤ := by rfl
/-- Single-node `glikonalGInit` is `glikonalGPartialInit` on `{i₀}` with zero initial loss. -/
theorem glikonalGPartialInit_singleton_zero {n : ℕ} (i₀ : Fin n) :
    glikonalGPartialInit {i₀} (fun _ ↦ 0) = glikonalGInit i₀ := by ext i <;> simp

/-- One while-loop iteration of windless `Glikonal-G`, popping the canonical argmin node from
`considered` and relaxing neighbors clearing terrain `E j ≤ z₀ - r`. -/
noncomputable def glikonalGStep {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : FMMState n :=
  if hne : st.considered.Nonempty then
    let i := selectMinConsidered st hne; let known' := insert i st.known
    let res := (gridNeighborList N i).foldl (fun (cv : Finset (Fin n) × (Fin n → WithTop ℝ)) j ↦
      if j ∈ known' then cv else match eikonalUpdate cv.2 j h g N with
        | ⊤ => cv | (r : ℝ) => if E j ≤ z₀ - r ∧ (r : WithTop ℝ) < cv.2 j then
            (insert j cv.1, Function.update cv.2 j (r : WithTop ℝ)) else cv)
      (st.considered.erase i, st.val)
    FMMState.mk known' res.1 res.2
  else st
/-- Explicit formula unfolding `glikonalGStep`. -/
theorem glikonalGStep_def {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : glikonalGStep E z₀ h g N st = if hne : st.considered.Nonempty then
      let i := selectMinConsidered st hne; let known' := insert i st.known
      let res := (gridNeighborList N i).foldl (fun (cv : Finset (Fin n) × (Fin n → WithTop ℝ)) j ↦
        if j ∈ known' then cv else match eikonalUpdate cv.2 j h g N with
          | ⊤ => cv | (r : ℝ) => if E j ≤ z₀ - r ∧ (r : WithTop ℝ) < cv.2 j then
              (insert j cv.1, Function.update cv.2 j (r : WithTop ℝ)) else cv)
        (st.considered.erase i, st.val)
      FMMState.mk known' res.1 res.2 else st := by rfl

private noncomputable def glikonalGRelax {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ)
    (N : GridNeighbors n) (U : Fin n → WithTop ℝ) (j : Fin n) : Option (WithTop ℝ) :=
  match eikonalUpdate U j h g N with
  | ⊤ => none | (r : ℝ) => if E j ≤ z₀ - r ∧ (r : WithTop ℝ) < U j then some (r : ℝ) else none
private lemma glikonalGStep_eq_gen {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n) :
    glikonalGStep E z₀ h g N = fmmGenStep N (glikonalGRelax E z₀ h g N) := by
  ext st : 1; rw [glikonalGStep_def]; unfold fmmGenStep
  by_cases hne : st.considered.Nonempty
  · simp only [hne, ↓reduceDIte]
    suffices hf : (gridNeighborList N (selectMinConsidered st hne)).foldl
        (fun (cv : Finset (Fin n) × (Fin n → WithTop ℝ)) j ↦
          if j ∈ insert (selectMinConsidered st hne) st.known then cv
          else match eikonalUpdate cv.2 j h g N with
            | ⊤ => cv | (r : ℝ) => if E j ≤ z₀ - r ∧ (r : WithTop ℝ) < cv.2 j then
                (insert j cv.1, Function.update cv.2 j (r : WithTop ℝ)) else cv)
        (st.considered.erase (selectMinConsidered st hne), st.val) =
      (gridNeighborList N (selectMinConsidered st hne)).foldl
        (fun (cv : FoldAcc n) j ↦
          if j ∈ insert (selectMinConsidered st hne) st.known then cv
          else match glikonalGRelax E z₀ h g N cv.2 j with
            | none => cv | some v => (insert j cv.1, Function.update cv.2 j v))
        (st.considered.erase (selectMinConsidered st hne), st.val) by
      exact congr_arg (fun res ↦ FMMState.mk _ res.1 res.2) hf
    congr 1; funext cv j; unfold glikonalGRelax; split_ifs; · rfl
    cases eikonalUpdate cv.2 j h g N with | top => rfl | coe r => dsimp only; split_ifs <;> rfl
  · simp only [hne, ↓reduceDIte]

/-- Windless `Glikonal-G` lost-altitude grid output obtained after $n$ Fast Marching iterations. -/
noncomputable def glikonalGNoWind {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) : Fin n → WithTop ℝ :=
  ((glikonalGStep E z₀ h g N)^[n] (glikonalGInit i₀)).val
/-- Explicit formula unfolding `glikonalGNoWind`. -/
theorem glikonalGNoWind_def {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) : glikonalGNoWind E i₀ z₀ h g N =
      ((glikonalGStep E z₀ h g N)^[n] (glikonalGInit i₀)).val := by rfl
/-- One step of `glikonalGStep` preserves disjointness of `known` and `considered`. -/
theorem glikonalGStep_disjoint {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) (hdisj : Disjoint st.known st.considered) :
    Disjoint (glikonalGStep E z₀ h g N st).known (glikonalGStep E z₀ h g N st).considered := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_disjoint N _ hdisj
/-- Disjointness of `known` and `considered` across all iterates of `glikonalGStep`. -/
theorem glikonalG_iter_disjoint {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) (k : ℕ) :
    Disjoint (((glikonalGStep E z₀ h g N)^[k] (glikonalGInit i₀)).known)
      (((glikonalGStep E z₀ h g N)^[k] (glikonalGInit i₀)).considered) := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_iter_disjoint N _ (by simp) k
/-- Strict unit growth of `known.card` under `glikonalGStep` whenever `considered` is nonempty. -/
theorem glikonalGStep_known_card {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) (hne : st.considered.Nonempty) (hdisj : Disjoint st.known st.considered) :
    (glikonalGStep E z₀ h g N st).known.card = st.known.card + 1 := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_known_card N _ hne hdisj
/-- Termination of `glikonalGStep` in at most $n$ steps from `glikonalGPartialInit`. -/
theorem glikonalGPartial_considered_eq_empty {n : ℕ} (E : Fin n → ℝ) (S₀ : Finset (Fin n))
    (U₀ : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n) :
    ((glikonalGStep E z₀ h g N)^[n] (glikonalGPartialInit S₀ U₀)).considered = ∅ := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_considered_eq_empty N _ (by simp)
/-- Termination of windless `Glikonal-G` in at most $n$ iterations. -/
theorem glikonalG_considered_eq_empty {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) :
    ((glikonalGStep E z₀ h g N)^[n] (glikonalGInit i₀)).considered = ∅ := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_considered_eq_empty N _ (by simp)
/-- Step $n$ of windless `Glikonal-G` is a fixed point of `glikonalGStep`. -/
theorem glikonalG_fixed_point {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) :
    glikonalGStep E z₀ h g N ((glikonalGStep E z₀ h g N)^[n] (glikonalGInit i₀)) =
      (glikonalGStep E z₀ h g N)^[n] (glikonalGInit i₀) := by
  have hemp := glikonalG_considered_eq_empty E i₀ z₀ h g N
  rw [glikonalGStep_eq_gen] at hemp ⊢; exact fmmGenStep_idle N _ (by simp [hemp])
/-- Monotonicity of `known` under `glikonalGStep`. -/
theorem glikonalGStep_known_subset {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : st.known ⊆ (glikonalGStep E z₀ h g N st).known := by
  rw [glikonalGStep_eq_gen]; exact fmmGenStep_known_subset N _ st
/-- Values of already-accepted nodes in `st.known` are frozen across `glikonalGStep`. -/
theorem glikonalGStep_val_eq_of_mem_known {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ)
    (N : GridNeighbors n) {st : FMMState n} {j : Fin n} (hj : j ∈ st.known) :
    (glikonalGStep E z₀ h g N st).val j = st.val j := by
  have hj' := glikonalGStep_known_subset E z₀ h g N st hj
  rw [glikonalGStep_eq_gen] at hj' ⊢; exact fmmGenStep_val_eq_of_mem_known' N _ hj'
/-- Pointwise nonincreasing property of grid values under `glikonalGStep`. -/
theorem glikonalGStep_val_le {n : ℕ} (E : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) (j : Fin n) : (glikonalGStep E z₀ h g N st).val j ≤ st.val j := by
  rw [glikonalGStep_eq_gen]; refine fmmGenStep_val_le N _ (fun U k v hr ↦ ?_) st j
  unfold glikonalGRelax at hr; cases heik : eikonalUpdate U k h g N with
  | top => rw [heik] at hr; exact nomatch hr
  | coe r =>
    rw [heik] at hr; dsimp only at hr; split_ifs at hr with hc
    injection hr with hv; exact hv ▸ hc.2.le
/-- `glikonalGNoWind` assigns zero lost altitude at the aircraft site `i₀`. -/
theorem glikonalGNoWind_self {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (z₀ h g : ℝ)
    (N : GridNeighbors n) : glikonalGNoWind E i₀ z₀ h g N i₀ = ((0 : ℝ) : WithTop ℝ) := by
  rw [glikonalGNoWind_def, glikonalGStep_eq_gen, glikonalGInit_def]
  exact fmmGenStep_singleton_self N _ i₀ _
/-- Obstacle clearance for partial-solution extension when seed values clear terrain on `S₀`. -/
theorem glikonalGPartial_obstacle_clearance {n : ℕ} (E : Fin n → ℝ) (S₀ : Finset (Fin n))
    (U₀ : Fin n → ℝ) (z₀ h g : ℝ) (N : GridNeighbors n) (hS₀ : ∀ i ∈ S₀, E i ≤ z₀ - U₀ i)
    (j : Fin n) (u : ℝ) (hu : ((glikonalGStep E z₀ h g N)^[n] (glikonalGPartialInit S₀ U₀)).val j =
      (u : WithTop ℝ)) : E j ≤ z₀ - u := by
  rw [glikonalGStep_eq_gen] at hu
  refine fmmGenStep_preserve_val N _ (P := fun m w ↦ ∀ v : ℝ, w = (v : WithTop ℝ) → E m ≤ z₀ - v)
    (fun U p w _ hr v hv ↦ ?_) (fun m v hv ↦ ?_) n j u hu
  · unfold glikonalGRelax at hr; cases heik : eikonalUpdate U p h g N with
    | top => rw [heik] at hr; exact nomatch hr
    | coe r =>
      rw [heik] at hr; dsimp only at hr; split_ifs at hr with hc
      injection hr with hw; rw [← hw, WithTop.coe_inj] at hv; exact hv ▸ hc.1
  · simp only [glikonalGPartialInit_val] at hv; split_ifs at hv with hm
    · rw [WithTop.coe_inj] at hv; exact hv ▸ hS₀ m hm
    · exact nomatch hv

/-- Obstacle-clearance and nonnegativity guarantee for windless `Glikonal-G`. -/
theorem glikonalGNoWind_obstacle_clearance {n : ℕ} {E : Fin n → ℝ} {i₀ : Fin n} {z₀ h g : ℝ}
    (N : GridNeighbors n) (hi₀ : E i₀ ≤ z₀) (hh : 0 < h) (hg : 0 < g) (j : Fin n) (u : ℝ)
    (hu : glikonalGNoWind E i₀ z₀ h g N j = (u : WithTop ℝ)) : E j ≤ z₀ - u ∧ 0 ≤ u := by
  rw [glikonalGNoWind_def, ← glikonalGPartialInit_singleton_zero i₀] at hu
  have hclear := glikonalGPartial_obstacle_clearance E {i₀} (fun _ ↦ 0) z₀ h g N
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi, sub_zero]; exact hi₀) j u hu
  rw [glikonalGPartialInit_singleton_zero i₀, glikonalGStep_eq_gen] at hu
  have hnn : ((0 : ℝ) : WithTop ℝ) ≤
      ((fmmGenStep N (glikonalGRelax E z₀ h g N))^[n] (glikonalGInit i₀)).val j := by
    refine fmmGenStep_preserve_val N _ (P := fun _ w ↦ ((0 : ℝ) : WithTop ℝ) ≤ w)
      (fun U p w hU hr ↦ ?_) (fun m ↦ by simp [glikonalGInit_val]; split_ifs <;> simp) n j
    unfold glikonalGRelax at hr; cases heik : eikonalUpdate U p h g N with
    | top => rw [heik] at hr; exact nomatch hr
    | coe r =>
      rw [heik] at hr; dsimp only at hr; split_ifs at hr
      injection hr with hw; subst hw; rw [← heik]
      have h0 : ∀ o, ((0 : ℝ) : WithTop ℝ) ≤
          evalGridVal (fun _ : Fin n ↦ ((0 : ℝ) : WithTop ℝ)) o := fun o ↦ by cases o <;> simp
      refine le_trans ?_ (le_trans (eikonalStencil_mono hh hg
        (le_min (h0 (N p 1)) (h0 (N p 3))) (le_min (h0 (N p 0)) (h0 (N p 2))))
        (eikonalUpdate_mono hh hg hU p N))
      simp only [eikonalStencil_coe_coe hh hg, WithTop.coe_le_coe]
      linarith [min_lt_eikonalStencilReal hh hg 0 0, min_self (0 : ℝ)]
  rw [hu, WithTop.coe_le_coe] at hnn; exact ⟨hclear, hnn⟩

/-! ### `Glikonal-M` Fast Marching Solver and Monotone Acceptance Order -/

/-- Initial Fast Marching state for `Glikonal-M` from airfield grid node `i₀`. -/
noncomputable def glikonalMInit {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) : FMMState n :=
  FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then (E i₀ : WithTop ℝ) else ⊤)
/-- Explicit record formula unfolding `glikonalMInit`. -/
theorem glikonalMInit_def {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) : glikonalMInit E i₀ =
    FMMState.mk ∅ {i₀} (fun i ↦ if i = i₀ then (E i₀ : WithTop ℝ) else ⊤) := by rfl
/-- Initially accepted set of `glikonalMInit` is empty. -/
@[simp] theorem glikonalMInit_known {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) :
    (glikonalMInit E i₀).known = ∅ := by rfl
/-- Initial frontier set of `glikonalMInit` is `{i₀}`. -/
@[simp] theorem glikonalMInit_considered {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) :
    (glikonalMInit E i₀).considered = {i₀} := by rfl
/-- Initial value array of `glikonalMInit`. -/
@[simp] theorem glikonalMInit_val {n : ℕ} (E : Fin n → ℝ) (i₀ i : Fin n) :
    (glikonalMInit E i₀).val i = if i = i₀ then (E i₀ : WithTop ℝ) else ⊤ := by rfl

/-- One while-loop iteration of `Glikonal-M`, popping the canonical argmin node and relaxing
non-accepted neighbors via `min (max (eikonalUpdate val j h g N) (E j)) (val j)`. -/
noncomputable def glikonalMStep {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : FMMState n :=
  if hne : st.considered.Nonempty then
    let i := selectMinConsidered st hne; let known' := insert i st.known
    let res := (gridNeighborList N i).foldl (fun (cv : Finset (Fin n) × (Fin n → WithTop ℝ)) j ↦
      if j ∈ known' then cv else (insert j cv.1, Function.update cv.2 j
        (min (max (eikonalUpdate cv.2 j h g N) (E j : WithTop ℝ)) (cv.2 j))))
      (st.considered.erase i, st.val)
    FMMState.mk known' res.1 res.2
  else st
/-- Explicit formula unfolding `glikonalMStep`. -/
theorem glikonalMStep_def {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : glikonalMStep E h g N st = if hne : st.considered.Nonempty then
      let i := selectMinConsidered st hne; let known' := insert i st.known
      let res := (gridNeighborList N i).foldl (fun (cv : Finset (Fin n) × (Fin n → WithTop ℝ)) j ↦
        if j ∈ known' then cv else (insert j cv.1, Function.update cv.2 j
          (min (max (eikonalUpdate cv.2 j h g N) (E j : WithTop ℝ)) (cv.2 j))))
        (st.considered.erase i, st.val)
      FMMState.mk known' res.1 res.2 else st := by rfl
private lemma glikonalMStep_eq_gen {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n) :
    glikonalMStep E h g N = fmmGenStep N (fun U j ↦
      some (min (max (eikonalUpdate U j h g N) (E j : WithTop ℝ)) (U j))) := rfl

/-- `Glikonal-M` minimal return altitude grid output obtained after $n$ Fast Marching iterations. -/
noncomputable def glikonalM {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) : Fin n → WithTop ℝ :=
  ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)).val
/-- Explicit formula unfolding `glikonalM`. -/
theorem glikonalM_def {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ) (N : GridNeighbors n) :
    glikonalM E i₀ h g N = ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)).val := by rfl
/-- Disjointness of `known` and `considered` across all iterates of `glikonalMStep`. -/
theorem glikonalM_iter_disjoint {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) (k : ℕ) :
    Disjoint (((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).known)
      (((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).considered) := by
  rw [glikonalMStep_eq_gen]; exact fmmGenStep_iter_disjoint N _ (by simp) k
/-- Strict unit growth of `known.card` under `glikonalMStep` whenever `considered` is nonempty. -/
theorem glikonalMStep_known_card {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) (hne : st.considered.Nonempty) (hdisj : Disjoint st.known st.considered) :
    (glikonalMStep E h g N st).known.card = st.known.card + 1 := by
  rw [glikonalMStep_eq_gen]; exact fmmGenStep_known_card N _ hne hdisj
/-- Termination of `Glikonal-M` in at most $n$ iterations. -/
theorem glikonalM_considered_eq_empty {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) :
    ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)).considered = ∅ := by
  rw [glikonalMStep_eq_gen]; exact fmmGenStep_considered_eq_empty N _ (by simp)
/-- Step $n$ of `Glikonal-M` is a fixed point of `glikonalMStep`. -/
theorem glikonalM_fixed_point {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) :
    glikonalMStep E h g N ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)) =
      (glikonalMStep E h g N)^[n] (glikonalMInit E i₀) := by
  have hemp := glikonalM_considered_eq_empty E i₀ h g N
  rw [glikonalMStep_eq_gen] at hemp ⊢; exact fmmGenStep_idle N _ (by simp [hemp])
/-- Monotonicity of `known` under `glikonalMStep`. -/
theorem glikonalMStep_known_subset {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : st.known ⊆ (glikonalMStep E h g N st).known := by
  rw [glikonalMStep_eq_gen]; exact fmmGenStep_known_subset N _ st
private lemma glikonalMStep_val_eq_of_mem_known' {n : ℕ} (E : Fin n → ℝ) (h g : ℝ)
    (N : GridNeighbors n) {st : FMMState n} {j : Fin n}
    (hj : j ∈ (glikonalMStep E h g N st).known) :
    (glikonalMStep E h g N st).val j = st.val j := by
  rw [glikonalMStep_eq_gen] at hj ⊢; exact fmmGenStep_val_eq_of_mem_known' N _ hj
/-- Values of already-accepted nodes in `st.known` are frozen across `glikonalMStep`. -/
theorem glikonalMStep_val_eq_of_mem_known {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    {st : FMMState n} {j : Fin n} (hj : j ∈ st.known) :
    (glikonalMStep E h g N st).val j = st.val j :=
  glikonalMStep_val_eq_of_mem_known' E h g N (glikonalMStep_known_subset E h g N st hj)
/-- Pointwise nonincreasing property of grid values under `glikonalMStep`. -/
theorem glikonalMStep_val_le {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) (j : Fin n) : (glikonalMStep E h g N st).val j ≤ st.val j := by
  rw [glikonalMStep_eq_gen]
  exact fmmGenStep_val_le N _ (fun _ _ _ hr ↦ by injection hr with hv; exact hv ▸ min_le_right _ _)
    st j
/-- Airfield boundary condition: `glikonalM` equals `E i₀` at the airfield node `i₀`. -/
theorem glikonalM_self {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ) (N : GridNeighbors n) :
    glikonalM E i₀ h g N i₀ = (E i₀ : WithTop ℝ) := by
  rw [glikonalM_def, glikonalMStep_eq_gen, glikonalMInit_def]
  exact fmmGenStep_singleton_self N _ i₀ _
/-- Universal obstacle-clearance lower bound: `E j ≤ glikonalM E i₀ h g N j` for every `j`. -/
theorem elevation_le_glikonalM {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) (j : Fin n) : (E j : WithTop ℝ) ≤ glikonalM E i₀ h g N j := by
  rw [glikonalM_def, glikonalMStep_eq_gen]
  refine fmmGenStep_preserve_val N _ (P := fun m w ↦ (E m : WithTop ℝ) ≤ w)
    (fun U p v hU hr ↦ by injection hr with hv; exact hv ▸ le_min (le_max_right _ _) (hU p))
    (fun m ↦ by simp only [glikonalMInit_val]; split_ifs with hm; · exact hm ▸ le_rfl
                · exact le_top) n j

private lemma eikonalUpdate_ne_top_of_mem {n : ℕ} {U : Fin n → WithTop ℝ} {j i : Fin n}
    {h g : ℝ} (hh : 0 < h) (hg : 0 < g) {N : GridNeighbors n}
    (hij : i ∈ gridNeighborSet N j) (hi : U i ≠ ⊤) :
    eikonalUpdate U j h g N ≠ ⊤ := by
  rw [eikonalUpdate_def, Ne, eikonalStencil_eq_top_iff hh hg, not_and_or]
  obtain ⟨d, hd⟩ := (mem_gridNeighborSet_iff N j i).mp hij
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hd
  · right; exact ne_top_of_le_ne_top hi (by rw [hd]; exact min_le_left _ _)
  · left; exact ne_top_of_le_ne_top hi (by rw [hd]; exact min_le_left _ _)
  · right; exact ne_top_of_le_ne_top hi (by rw [hd]; exact min_le_right _ _)
  · left; exact ne_top_of_le_ne_top hi (by rw [hd]; exact min_le_right _ _)

private lemma foldl_insert_mem {n : ℕ} (known' : Finset (Fin n)) (valFn : FoldAcc n → Fin n →
    WithTop ℝ) (m : Fin n) : ∀ (l : List (Fin n)) (a₀ : FoldAcc n),
    m ∈ (l.foldl (fun cv j ↦ if j ∈ known' then cv
      else (insert j cv.1, Function.update cv.2 j (valFn cv j))) a₀).1 ↔
      m ∈ a₀.1 ∨ (m ∈ l ∧ m ∉ known')
  | [], a₀ => by simp
  | b :: l, a₀ => by
    rw [List.foldl_cons, foldl_insert_mem known' valFn m l]; split_ifs with hb
    · simp only [List.mem_cons]
      exact ⟨fun h ↦ h.imp_right fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩,
        fun h ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ h1.elim (fun heq ↦ absurd (heq ▸ hb) h2)
          (fun hl ↦ Or.inr ⟨hl, h2⟩)⟩
    · simp only [Finset.mem_insert, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (fun heq ↦ Or.inr ⟨Or.inl heq, heq ▸ hb⟩) Or.inl)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Or.inr h1, h2⟩),
        fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inr h1)) fun ⟨h1, h2⟩ ↦
          h1.elim (fun heq ↦ Or.inl (Or.inl heq)) (fun hl ↦ Or.inr ⟨hl, h2⟩)⟩

private lemma glikonalMStep_known_union {n : ℕ} (E : Fin n → ℝ) (h g : ℝ) (N : GridNeighbors n)
    {st : FMMState n} (hne : st.considered.Nonempty) :
    (glikonalMStep E h g N st).known = insert (selectMinConsidered st hne) st.known ∧
    (glikonalMStep E h g N st).known ∪ (glikonalMStep E h g N st).considered =
      st.known ∪ st.considered ∪ gridNeighborSet N (selectMinConsidered st hne) := by
  have hi := selectMinConsidered_mem st hne
  rw [glikonalMStep_def]
  simp only [hne, ↓reduceDIte]
  constructor
  · trivial
  · ext m
    simp only [Finset.mem_union]
    rw [foldl_insert_mem]
    simp only [Finset.mem_erase, Finset.mem_insert, gridNeighborSet_def, List.mem_toFinset]
    by_cases hmi : m = selectMinConsidered st hne <;> subst_vars <;> tauto

private def glikonalMFullInv {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ) (N : GridNeighbors n)
    (st : FMMState n) : Prop :=
  i₀ ∈ st.known ∪ st.considered ∧
    (∀ a ∈ st.known, ∀ b ∈ gridNeighborSet N a, b ∈ st.known ∪ st.considered) ∧
    (∀ m, m ∉ st.known ∪ st.considered → st.val m = ⊤) ∧
    (0 < h → 0 < g → IsSymmetricGrid N → ∀ m ∈ st.known ∪ st.considered, st.val m ≠ ⊤) ∧
    (0 < h → 0 < g → IsSymmetricGrid N → ∀ j, j ∉ st.known →
      st.val j ≤ max (eikonalUpdate (fun m ↦ if m ∈ st.known then st.val m else ⊤) j h g N) (E j))

private lemma glikonalMFullInv_iter {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) (h g : ℝ)
    (N : GridNeighbors n) :
    ∀ k : ℕ, glikonalMFullInv E i₀ h g N ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀))
  | 0 => ⟨by simp, by simp,
      fun m hm ↦ by
        simp only [Function.iterate_zero, id_eq, glikonalMInit_known, glikonalMInit_considered,
          Finset.empty_union, Finset.mem_singleton] at hm
        simp [hm],
      fun _ _ _ m hm ↦ by
        simp only [Function.iterate_zero, id_eq, glikonalMInit_known, glikonalMInit_considered,
          Finset.empty_union, Finset.mem_singleton] at hm
        subst hm; simp,
      fun _ _ _ j _ ↦ by
        have hev : ∀ o, evalGridVal (fun _ : Fin n ↦ (⊤ : WithTop ℝ)) o = ⊤ :=
          fun o ↦ by cases o <;> rfl
        simp [eikonalUpdate_def, hev]⟩
  | k + 1 => by
    obtain ⟨hi₀, hfr, hfar, hfin, hbd⟩ := glikonalMFullInv_iter E i₀ h g N k
    set st := (glikonalMStep E h g N)^[k] (glikonalMInit E i₀)
    rw [Function.iterate_succ_apply']
    by_cases hne : st.considered.Nonempty
    · obtain ⟨hkn_eq, hun_eq⟩ := glikonalMStep_known_union E h g N hne
      set i := selectMinConsidered st hne; set known' := insert i st.known
      let stepFn : FoldAcc n → Fin n → FoldAcc n := fun cv j ↦
        if j ∈ known' then cv else (insert j cv.1, Function.update cv.2 j
          (min (max (eikonalUpdate cv.2 j h g N) (E j : WithTop ℝ)) (cv.2 j)))
      have hval' : (glikonalMStep E h g N st).val =
          ((gridNeighborList N i).foldl stepFn (st.considered.erase i, st.val)).2 := by
        rw [glikonalMStep_def]; simp only [hne, ↓reduceDIte]; rfl
      have hsub : st.known ∪ st.considered ⊆
          (glikonalMStep E h g N st).known ∪ (glikonalMStep E h g N st).considered := by
        rw [hun_eq]; exact Finset.subset_union_left
      refine ⟨hsub hi₀, fun a ha b hb ↦ ?_, fun m hm ↦ ?_, fun hh hg hN m hm ↦ ?_,
        fun hh hg hN j hj_nkn ↦ ?_⟩
      · rw [hkn_eq] at ha; rcases Finset.mem_insert.mp ha with rfl | ha_old
        · rw [hun_eq]; exact Finset.mem_union_right _ hb
        · exact hsub (hfr a ha_old b hb)
      · rw [hun_eq, Finset.mem_union, not_or] at hm
        rw [hval']
        refine (foldAcc_preserve (fun cv ↦ m ∉ cv.1 → cv.2 m = st.val m) stepFn
          (fun cv c hcv hmc ↦ ?_) _ _ (fun _ ↦ rfl) ?_).trans (hfar m hm.1)
        · dsimp only [stepFn] at hmc ⊢; split_ifs at hmc ⊢ with hc; · exact hcv hmc
          have hne_mc : m ≠ c := fun heq ↦ hmc (heq ▸ Finset.mem_insert_self _ _)
          simpa [Function.update_of_ne hne_mc] using
            hcv (fun h1 ↦ hmc (Finset.mem_insert_of_mem h1))
        · rw [foldl_insert_mem]; simp only [Finset.mem_erase]
          rintro (⟨_, hmc⟩ | ⟨hl, _⟩)
          · exact hm.1 (Finset.mem_union_right _ hmc)
          · exact hm.2 (List.mem_toFinset.mpr hl)
      · rw [hun_eq] at hm; rcases Finset.mem_union.mp hm with hm_old | hm_nb
        · exact ne_top_of_le_ne_top (hfin hh hg hN m hm_old) (glikonalMStep_val_le E h g N st m)
        · by_cases hm_kn : m ∈ known'
          · rcases Finset.mem_insert.mp hm_kn with rfl | hm_old
            · exact ne_top_of_le_ne_top (hfin hh hg hN _ (Finset.mem_union_right _
                (selectMinConsidered_mem st hne))) (glikonalMStep_val_le E h g N st _)
            · exact ne_top_of_le_ne_top (hfin hh hg hN m (Finset.mem_union_left _ hm_old))
                (glikonalMStep_val_le E h g N st m)
          · have hi_fin :=
              hfin hh hg hN i (Finset.mem_union_right _ (selectMinConsidered_mem st hne))
            rw [hval']; rw [gridNeighborSet_def, List.mem_toFinset] at hm_nb
            exact foldAcc_establish (fun cv ↦ cv.2 i = st.val i) (fun cv ↦ cv.2 m ≠ ⊤) stepFn m
              (fun cv c hcv ↦ by
                dsimp only [stepFn]; split_ifs with hc; · exact hcv
                simpa [Function.update_of_ne (fun hic : i = c ↦ hc (hic ▸ Finset.mem_insert_self _
                  _))] using hcv)
              (fun cv hcv ↦ by
                dsimp only [stepFn]; simp only [hm_kn, ↓reduceIte, Function.update_self]
                have heik := eikonalUpdate_ne_top_of_mem hh hg ((hN i m).mp
                  (by rwa [gridNeighborSet_def, List.mem_toFinset])) (hcv.symm ▸ hi_fin)
                refine ne_top_of_le_ne_top (fun htop ↦ ?_) (min_le_left _ _)
                rcases max_choice (eikonalUpdate cv.2 m h g N) (E m : WithTop ℝ) with h1 | h1 <;>
                  rw [h1] at htop
                · exact heik htop
                · exact WithTop.coe_ne_top htop)
              (fun cv c _ hm_ne ↦ by
                dsimp only [stepFn]; split_ifs; · exact hm_ne
                by_cases hmc : m = c
                · subst hmc; simp only [Function.update_self]
                  exact ne_top_of_le_ne_top hm_ne (min_le_right _ _)
                · simpa [Function.update_of_ne hmc] using hm_ne) _ _ rfl hm_nb
      · have hj_kn' : j ∉ known' := by rwa [hkn_eq] at hj_nkn
        have hkn_val : ∀ p ∈ known', (glikonalMStep E h g N st).val p = st.val p := fun p hp ↦
          glikonalMStep_val_eq_of_mem_known' E h g N (hkn_eq ▸ hp)
        by_cases hji_nb : j ∈ gridNeighborSet N i
        · rw [gridNeighborSet_def, List.mem_toFinset] at hji_nb
          let mask' := fun m ↦ if m ∈ (glikonalMStep E h g N st).known then
            (glikonalMStep E h g N st).val m else (⊤ : WithTop ℝ)
          change (glikonalMStep E h g N st).val j ≤
            max (eikonalUpdate mask' j h g N) (E j : WithTop ℝ); rw [hval']
          exact foldAcc_establish (fun cv ↦ ∀ m ∈ known', cv.2 m = st.val m)
            (fun cv ↦ cv.2 j ≤ max (eikonalUpdate mask' j h g N) (E j : WithTop ℝ)) stepFn j
            (fun cv c hcv m hm ↦ by
              dsimp only [stepFn]; split_ifs with hc; · exact hcv m hm
              simpa [Function.update_of_ne (fun hmc : m = c ↦ hc (hmc ▸ hm))] using hcv m hm)
            (fun cv hcv ↦ by
              dsimp only [stepFn]; simp only [hj_kn', ↓reduceIte, Function.update_self]
              refine le_trans (min_le_left _ _)
                (max_le_max_right _ (eikonalUpdate_mono hh hg ?_ j N))
              intro m; simp only [mask', hkn_eq]; split_ifs with hm
              · rw [hcv m hm, hkn_val m hm]
              · exact le_top)
            (fun cv c _ hj_bd ↦ by
              dsimp only [stepFn]; split_ifs; · exact hj_bd
              by_cases hjc : j = c
              · subst hjc; simp only [Function.update_self]; exact le_trans (min_le_right _ _) hj_bd
              · simpa [Function.update_of_ne hjc] using hj_bd) _ _ (fun _ _ ↦ rfl) hji_nb
        · have hij_not : i ∉ gridNeighborSet N j := fun hm ↦ hji_nb ((hN j i).mp hm)
          have heval : ∀ d : Fin 4,
              evalGridVal (fun m ↦ if m ∈ (glikonalMStep E h g N st).known then
                (glikonalMStep E h g N st).val m else ⊤) (N j d) =
              evalGridVal (fun m ↦ if m ∈ st.known then st.val m else ⊤) (N j d) := by
            intro d; cases hnd : N j d with
            | none => rfl
            | some m =>
              have hmi : m ≠ i := fun heq ↦
                hij_not ((mem_gridNeighborSet_iff N j i).mpr ⟨d, heq ▸ hnd⟩)
              simp only [evalGridVal_some, hkn_eq, known', Finset.mem_insert, hmi, false_or]
              split_ifs with hm; · rw [hkn_val m (Finset.mem_insert_of_mem hm)]
              · rfl
          rw [eikonalUpdate_def, heval 0, heval 1, heval 2, heval 3, ← eikonalUpdate_def]
          exact le_trans (glikonalMStep_val_le E h g N st j)
            (hbd hh hg hN j (fun hm ↦ hj_kn' (Finset.mem_insert_of_mem hm)))
    · have hidle : glikonalMStep E h g N st = st := by
        rw [glikonalMStep_eq_gen]; exact fmmGenStep_idle N _ hne
      rw [hidle]; exact ⟨hi₀, hfr, hfar, hfin, hbd⟩

/-- Finiteness and acceptance of `Glikonal-M` on connected components of a symmetric grid
(`h > 0`, `g > 0`). -/
theorem glikonalM_ne_top_and_mem_known_of_reachable {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n)
    {h g : ℝ} (hh : 0 < h) (hg : 0 < g) {N : GridNeighbors n} (hN : IsSymmetricGrid N)
    {j : Fin n}
    (hreach : Relation.ReflTransGen (fun a b ↦ b ∈ gridNeighborSet N a) i₀ j) :
    glikonalM E i₀ h g N j ≠ ⊤ ∧
      j ∈ ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)).known := by
  obtain ⟨hi₀, hfr, _, hfin, _⟩ := glikonalMFullInv_iter E i₀ h g N n
  have hemp := glikonalM_considered_eq_empty E i₀ h g N
  have hj_kn : j ∈ ((glikonalMStep E h g N)^[n] (glikonalMInit E i₀)).known := by
    induction hreach with
    | refl => rwa [hemp, Finset.union_empty] at hi₀
    | tail _ hab ih => have hb := hfr _ ih _ hab; rwa [hemp, Finset.union_empty] at hb
  exact ⟨hfin hh hg hN j (Finset.mem_union_left _ hj_kn), hj_kn⟩

private lemma min_eikonalStencil_le {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (ux uy vi : WithTop ℝ) :
    min (eikonalStencil h g ux uy) vi ≤ eikonalStencil h g (min ux vi) (min uy vi) := by
  cases hr : eikonalStencil h g (min ux vi) (min uy vi) with
  | top => exact le_top
  | coe t =>
    rcases le_or_gt vi (t : WithTop ℝ) with hle | hlt
    · exact (min_le_right _ _).trans hle
    · have heq := NumericalAnalysis.godunovLocal_eq_of_ge_and_eq_on_lt (fin2_step_pos hh) hg
        (m₁ := ![min ux vi, min uy vi]) (m₂ := ![ux, uy]) (t := t)
        (by simpa [eikonalStencil_def] using hr)
        (fun ν ↦ by fin_cases ν <;> simp)
        (fun ν hν ↦ by
          fin_cases ν <;>
            (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hν ⊢
             rcases min_choice _ vi with hm | hm
             · exact hm.symm
             · exact absurd (lt_trans (hm ▸ hν) hlt) (lt_irrefl _)))
      rw [eikonalStencil_def, heq]; exact min_le_left _ _

private lemma glikonalMStep_lower_bound {n : ℕ} {E : Fin n → ℝ} (i₀ : Fin n) {h g : ℝ} (hh : 0 < h)
    (hg : 0 < g) {N : GridNeighbors n} (hN : IsSymmetricGrid N) (k : ℕ)
    (hne : (((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).considered).Nonempty) (q : Fin n)
    (hq : q ∉ ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).known) :
    ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).val
        (selectMinConsidered ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)) hne) ≤
      (glikonalMStep E h g N ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀))).val q := by
  obtain ⟨_, _, hfar, _, hbd⟩ := glikonalMFullInv_iter E i₀ h g N k
  set st := (glikonalMStep E h g N)^[k] (glikonalMInit E i₀)
  set i := selectMinConsidered st hne; have hne_st : st.considered.Nonempty := hne
  change st.val i ≤ (glikonalMStep E h g N st).val q
  rw [glikonalMStep_def E h g N st]; simp only [hne_st, ↓reduceDIte]
  let mask := fun m ↦ if m ∈ st.known then st.val m else (⊤ : WithTop ℝ)
  have hinit_le : ∀ r, r ∉ st.known → st.val i ≤ st.val r := fun r hr ↦ by
    by_cases hrc : r ∈ st.considered; · exact selectMinConsidered_le st hne r hrc
    · rw [hfar r (Finset.notMem_union.mpr ⟨hr, hrc⟩)]; exact le_top
  refine (foldAcc_preserve
    (fun cv ↦ (∀ m ∈ st.known, cv.2 m = st.val m) ∧ ∀ r, r ∉ st.known → st.val i ≤ cv.2 r) _
    (fun cv j ⟨hkn_eq, hq_le⟩ ↦ ?_) _ (st.considered.erase i, st.val) ⟨fun _ _ ↦ rfl, hinit_le⟩).2
    q hq
  split_ifs with hj_kn; · exact ⟨hkn_eq, hq_le⟩
  have hj_old : j ∉ st.known := fun hm ↦ hj_kn (Finset.mem_insert_of_mem hm)
  refine ⟨fun m hm ↦ by
    simpa [Function.update_of_ne (fun hmj : m = j ↦ hj_old (hmj ▸ hm))] using hkn_eq m hm,
    fun r hr ↦ ?_⟩
  by_cases hrj : r = j
  · subst hrj; simp only [Function.update_self]; refine le_min ?_ (hq_le r hr)
    rcases le_max_iff.mp (le_trans (hinit_le r hr) (hbd hh hg hN r hr)) with heik | hej
    · have hev : ∀ o, min (evalGridVal mask o) (st.val i) ≤ evalGridVal cv.2 o := by
        rintro (_ | m); · exact le_top
        simp only [evalGridVal_some, mask]; split_ifs with hm
        · rw [hkn_eq m hm]; exact min_le_left _ _
        · rw [top_inf_eq]; exact hq_le m hm
      have hmin2 : ∀ d₁ d₂ : Fin 4, min (min (evalGridVal mask (N r d₁))
          (evalGridVal mask (N r d₂))) (st.val i) ≤
          min (evalGridVal cv.2 (N r d₁)) (evalGridVal cv.2 (N r d₂)) := fun d₁ d₂ ↦
        le_min ((min_le_min_right _ (min_le_left _ _)).trans (hev _))
          ((min_le_min_right _ (min_le_right _ _)).trans (hev _))
      rw [eikonalUpdate_def] at heik ⊢
      exact le_max_of_le_left ((min_eq_right heik).symm.trans_le
        ((min_eikonalStencil_le hh hg _ _ _).trans
          (eikonalStencil_mono hh hg (hmin2 1 3) (hmin2 0 2))))
    · exact le_max_of_le_right hej
  · simpa [Function.update_of_ne hrj] using hq_le r hr

/-- Fast Marching monotone acceptance order for `Glikonal-M`: accepted frontier minima are
nondecreasing across consecutive iterations. -/
theorem glikonalMStep_selectMinConsidered_le {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) {h g : ℝ}
    (hh : 0 < h) (hg : 0 < g) {N : GridNeighbors n} (hN : IsSymmetricGrid N) (k : ℕ)
    (hne : (((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).considered).Nonempty)
    (hne' : (((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)).considered).Nonempty) :
    ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).val
        (selectMinConsidered ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)) hne) ≤
      ((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)).val
        (selectMinConsidered ((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)) hne') := by
  set st_k := (glikonalMStep E h g N)^[k] (glikonalMInit E i₀)
  have hstep_eq : (glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀) =
      glikonalMStep E h g N st_k := Function.iterate_succ_apply' _ _ _
  set j := selectMinConsidered ((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)) hne'
  have hj_c : j ∈ (glikonalMStep E h g N st_k).considered := by
    rw [← hstep_eq]; exact selectMinConsidered_mem _ hne'
  have hj_nkn' : j ∉ (glikonalMStep E h g N st_k).known :=
    Finset.disjoint_right.mp (by rw [← hstep_eq]; exact glikonalM_iter_disjoint E i₀ h g N (k + 1))
      hj_c
  have hj_nkn : j ∉ st_k.known := fun hm ↦ hj_nkn' (glikonalMStep_known_subset E h g N st_k hm)
  simpa [hstep_eq] using glikonalMStep_lower_bound (E := E) i₀ hh hg hN k hne j hj_nkn

/-- Consecutive accepted nodes in `Glikonal-M` have nondecreasing final `glikonalM` values. -/
theorem glikonalM_selectMinConsidered_le {n : ℕ} (E : Fin n → ℝ) (i₀ : Fin n) {h g : ℝ}
    (hh : 0 < h) (hg : 0 < g) {N : GridNeighbors n} (hN : IsSymmetricGrid N) (k : ℕ)
    (hne : (((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).considered).Nonempty)
    (hne' : (((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)).considered).Nonempty) :
    glikonalM E i₀ h g N
        (selectMinConsidered ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)) hne) ≤
      glikonalM E i₀ h g N
        (selectMinConsidered ((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)) hne') := by
  have h1 : glikonalM E i₀ h g N (selectMinConsidered _ hne) =
      ((glikonalMStep E h g N)^[k] (glikonalMInit E i₀)).val (selectMinConsidered _ hne) := by
    simpa [glikonalM_def, glikonalMStep_eq_gen] using fmmGenStep_val_selectMin_eq N _
      (st₀ := glikonalMInit E i₀) (by simp) k (by simpa [glikonalMStep_eq_gen] using hne)
  have h2 : glikonalM E i₀ h g N (selectMinConsidered _ hne') =
      ((glikonalMStep E h g N)^[k + 1] (glikonalMInit E i₀)).val (selectMinConsidered _ hne') := by
    simpa [glikonalM_def, glikonalMStep_eq_gen] using fmmGenStep_val_selectMin_eq N _
      (st₀ := glikonalMInit E i₀) (by simp) (k + 1) (by simpa [glikonalMStep_eq_gen] using hne')
  rw [h1, h2]; exact glikonalMStep_selectMinConsidered_le E i₀ hh hg hN k hne hne'

end Papers.arxiv_2407_18056
