module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin, Demyan V. Yarmoshik,
   "Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium
   distribution of traffic flows", arXiv:2403.04863, https://arxiv.org/abs/2403.04863v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin and Demyan V. Yarmoshik,
"Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium distribution
of traffic flows", arXiv:2403.04863 (v1), https://arxiv.org/abs/2403.04863v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2403_04863/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Papers.arxiv_2403_04863.Beckmann

import TauCeti.Analysis.Convex.Extrema

/-!
# Relative Gap, Linearization Duality Bounds, and Free-Flow Lower Bounds

This module formalizes the primal upper bound, first-order linearization lower bound, Frank-Wolfe
duality gap representation, running best lower bound, and relative-gap optimality bounds from the
experimental evaluation framework of Ignashin and Yarmoshik, *Modifications of the Frank-Wolfe
algorithm in the problem of finding an equilibrium distribution of traffic flows*
(`arXiv:2403.04863v1`), together with specializations to the Beckmann traffic assignment model and
the Mitradjieva-Lindberg positive free-flow lower bound.

## Main declarations

* **Primal upper bound, best lower bound, and relative gap**:
  `Papers.arxiv_2403_04863.upperBoundVal` , `Papers.arxiv_2403_04863.bestLowerBound` ,
  `Papers.arxiv_2403_04863.bestLowerBound_zero` ,
  `Papers.arxiv_2403_04863.bestLowerBound_one` ,
  `Papers.arxiv_2403_04863.le_bestLowerBound_of_mem` ,
  `Papers.arxiv_2403_04863.le_bestLowerBound_self` ,
  `Papers.arxiv_2403_04863.bestLowerBound_le_iff` ,
  `Papers.arxiv_2403_04863.bestLowerBound_mono`, `Papers.arxiv_2403_04863.bestLowerBound_succ`,
  `Papers.arxiv_2403_04863.relativeGap`, `Papers.arxiv_2403_04863.relativeGap_self`,
  `Papers.arxiv_2403_04863.relativeGap_eq_div_sub_one` ,
  `Papers.arxiv_2403_04863.relativeGap_nonneg` ,
  `Papers.arxiv_2403_04863.relativeGap_eq_zero_iff` ,
  `Papers.arxiv_2403_04863.relativeGap_pos_iff` .
* **First-order linearization lower bound and Frank-Wolfe duality gap**:
  `Papers.arxiv_2403_04863.linearizationLowerBound` ,
  `Papers.arxiv_2403_04863.linearizationLowerBound_singleton` ,
  `Papers.arxiv_2403_04863.bddBelow_linearization_image_of_isBounded`,
  `Papers.arxiv_2403_04863.linearizationLowerBound_le_of_mem`,
  `Papers.arxiv_2403_04863.linearizationLowerBound_le_self`,
  `Papers.arxiv_2403_04863.le_linearizationLowerBound_iff` ,
  `Papers.arxiv_2403_04863.linearizationFWGap` ,
  `Papers.arxiv_2403_04863.linearizationFWGap_self` ,
  `Papers.arxiv_2403_04863.linearizationFWGap_zero_left` ,
  `Papers.arxiv_2403_04863.linearizationFWGap_nonneg`,
  `Papers.arxiv_2403_04863.linearizationFWGap_eq_frankWolfeGap`,
  `Papers.arxiv_2403_04863.linearizationLowerBound_eq_add_inner_sub`,
  `Papers.arxiv_2403_04863.linearizationLowerBound_eq_sub_fwGap`,
  `Papers.arxiv_2403_04863.add_inner_curr_sub_eq_add_fwGap`,
  `Papers.arxiv_2403_04863.add_inner_curr_sub_ne_linearizationLowerBound`.
* **Convexity duality bounds and guarded relative-gap inequalities**:
  `Papers.arxiv_2403_04863.linearizationLowerBound_le_of_convex`,
  `Papers.arxiv_2403_04863.linearizationLowerBound_le_of_convexOn`,
  `Papers.arxiv_2403_04863.bestLowerBound_le_of_convex`,
  `Papers.arxiv_2403_04863.rel_suboptimality_le_relativeGap`,
  `Papers.arxiv_2403_04863.rel_suboptimality_le_relativeGap_of_isMinOn`,
  `Papers.arxiv_2403_04863.relativeGap_neg_of_bestLowerBound_neg`,
  `Papers.arxiv_2403_04863.relativeGap_le_fwGap_div_bestLowerBound`,
  `Papers.arxiv_2403_04863.fwGap_div_bestLowerBound_lt_relativeGap_of_ascent`.
* **Beckmann traffic specializations and positive free-flow lower bound**:
  `Papers.arxiv_2403_04863.linearizationLowerBound_beckmannPotential_le`,
  `Papers.arxiv_2403_04863.bestLowerBound_beckmannPotential_le`,
  `Papers.arxiv_2403_04863.rel_suboptimality_beckmannPotential_le_relativeGap`,
  `Papers.arxiv_2403_04863.relativeGap_beckmannPotential_le_fwGap_div_bestLowerBound`,
  `Papers.arxiv_2403_04863.freeFlowLowerBound`,
  `Papers.arxiv_2403_04863.freeFlowLowerBound_eq_linearizationLowerBound_zero`,
  `Papers.arxiv_2403_04863.freeFlowLowerBound_nonneg`,
  `Papers.arxiv_2403_04863.freeFlowLowerBound_le_beckmannPotential`,
  `Papers.arxiv_2403_04863.freeFlowCost_pos_of_mem_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.freeFlowLowerBound_pos_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.augmentedBestLowerBound`,
  `Papers.arxiv_2403_04863.le_augmentedBestLowerBound_left`,
  `Papers.arxiv_2403_04863.le_augmentedBestLowerBound_right`,
  `Papers.arxiv_2403_04863.augmentedBestLowerBound_pos_of_pos`,
  `Papers.arxiv_2403_04863.augmentedBestLowerBound_mono`,
  `Papers.arxiv_2403_04863.augmentedBestLowerBound_pos_and_le_beckmannPotential`,
  `Papers.arxiv_2403_04863.augmentedBestLowerBound_beckmann_pos_and_le`,
  `Papers.arxiv_2403_04863.rel_suboptimality_beckmannPotential_le_augmented_relativeGap`,
  `Papers.arxiv_2403_04863.augmented_relativeGap_le_fwGap_div`,
  `Papers.arxiv_2403_04863.exists_beckmann_neg_lb_and_pos_augmented_fin2`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2403.04863v1`), paragraph
"Эксперименты", lines 509--553:
* Relative gap and upper bound (`\tag{relative gap}`, `\tag{upper bound}`, lines 513--522):
  `relativeGap`, `upperBoundVal`, `relativeGap_nonneg`.
* Linearization lower bound and Frank-Wolfe gap (`\tag{def lower bound}`, `\tag{FW gap}`,
  `\tag{LB with FW gap}`, lines 524--533): `linearizationLowerBound`,
  `bddBelow_linearization_image_of_isBounded`, `linearizationFWGap`,
  `linearizationFWGap_eq_frankWolfeGap`, `linearizationLowerBound_eq_add_inner_sub`,
  `linearizationLowerBound_eq_sub_fwGap`, `add_inner_curr_sub_eq_add_fwGap`,
  `add_inner_curr_sub_ne_linearizationLowerBound`.
* Best running lower bound (`\tag{best lower bound}`, lines 535--538): `bestLowerBound`,
  `le_bestLowerBound_of_mem`, `le_bestLowerBound_self`, `bestLowerBound_mono`.
* Convexity duality bounds and relative-gap comparisons (`\tag{convex}`, lines 540--552):
  `linearizationLowerBound_le_of_convex`, `bestLowerBound_le_of_convex`,
  `rel_suboptimality_le_relativeGap`, `relativeGap_le_fwGap_div_bestLowerBound`, together with
  their Beckmann specializations on `edgeFlowPolytope` and the Mitradjieva-Lindberg positive
  free-flow baseline (`freeFlowLowerBound`, `augmentedBestLowerBound`).

## Formalization Notes

* **Sign in the middle step of `\tag{LB with FW gap}` (`arXiv:2403.04863v1`, line 532)**:
  Line 532 writes $LB_k = \Psi(f^k) + \langle \nabla \Psi(f^k), f^k - s_k^{FW} \rangle =
  \Psi(f^k) - g^k$. Since $s_k^{FW}$ minimizes $y \mapsto \langle \nabla \Psi(f^k), y \rangle$
  over the feasible flow polytope, substituting $y = s_k^{FW}$ into `\tag{def lower bound}` yields
  the middle expression $\Psi(f^k) + \langle \nabla \Psi(f^k), s_k^{FW} - f^k \rangle$
  (`linearizationLowerBound_eq_add_inner_sub`), which indeed equals the outer expression
  $\Psi(f^k) - g^k$ (`linearizationLowerBound_eq_sub_fwGap`). By contrast, the printed middle
  expression $\Psi(f^k) + \langle \nabla \Psi(f^k), f^k - s_k^{FW} \rangle$ equals
  $\Psi(f^k) + g^k$ (`add_inner_curr_sub_eq_add_fwGap`), which differs from $LB_k$ whenever
  $g^k \neq 0$ (`add_inner_curr_sub_ne_linearizationLowerBound`).
* **Positivity and descent conditions in lines 546 and 551 (`arXiv:2403.04863v1`)**:
  Line 546 bounds $(\Psi(f^{k+1}) - \Psi(f^*)) / \Psi(f^*) \le (\Psi(f^{k+1}) - BLB_k) / BLB_k$,
  and line 551 bounds $RG_k \le (\Psi(f^k) - LB_k) / BLB_k = g^k / BLB_k$. Dividing by $BLB_k$
  while preserving order requires $0 < BLB_k$ (`rel_suboptimality_le_relativeGap`); when
  $BLB_k < 0 < \Psi(f^*) < \Psi(f^{k+1})$ (which occurs on congested initial flows in standard BPR
  road networks, see `exists_beckmann_neg_lb_and_pos_augmented_fin2`), $RG_k < 0$ whereas the
  primal relative suboptimality is strictly positive (`relativeGap_neg_of_bestLowerBound_neg`).
  Line 551 additionally uses monotone objective non-increase $\Psi(f^{k+1}) \le \Psi(f^k)$
  (`relativeGap_le_fwGap_div_bestLowerBound`, `fwGap_div_bestLowerBound_lt_relativeGap_of_ascent`).
  Incorporating the positive free-flow lower bound (`freeFlowLowerBound`,
  `augmentedBestLowerBound`) guarantees $0 < ABLB_k \le \Psi(f^*)$ unconditionally for all
  $k \ge 1$ on every network with positive demand between distinct endpoints
  (`augmentedBestLowerBound_pos_and_le_beckmannPotential`).
-/

@[expose] public section

namespace Papers.arxiv_2403_04863

open Finset Filter
open scoped InnerProductSpace Topology

/-! ### Primal upper bound, best running lower bound, and relative gap -/

section ScalarBounds

/-- Primal upper bound $UBD_k = \Psi(f^{k+1})$ evaluated at the next iterate `fNext`. -/
def upperBoundVal {V : Type*} (Ψ : V → ℝ) (fNext : V) : ℝ := Ψ fNext

theorem upperBoundVal_def {V : Type*} (Ψ : V → ℝ) (fNext : V) :
    upperBoundVal Ψ fNext = Ψ fNext := rfl

@[simp, grind =]
theorem upperBoundVal_apply {V : Type*} (Ψ : V → ℝ) (fNext : V) :
    upperBoundVal Ψ fNext = Ψ fNext := rfl

/-- Running best lower bound $BLB_k = \max_{m \in \{1, \dots, k\}} LB_m$ over iterations
`1, ..., k` when `1 ≤ k`, defaulting to `0` at `k = 0`. -/
noncomputable def bestLowerBound (LB : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (Finset.Icc 1 k).sup' (Finset.nonempty_Icc.mpr hk) LB else 0

theorem bestLowerBound_def (LB : ℕ → ℝ) (k : ℕ) :
    bestLowerBound LB k =
      if hk : 1 ≤ k then (Finset.Icc 1 k).sup' (Finset.nonempty_Icc.mpr hk) LB else 0 := rfl

@[simp, grind =]
theorem bestLowerBound_zero (LB : ℕ → ℝ) : bestLowerBound LB 0 = 0 := by
  simp [bestLowerBound_def]

@[simp, grind =]
theorem bestLowerBound_one (LB : ℕ → ℝ) : bestLowerBound LB 1 = LB 1 := by
  simp [bestLowerBound_def]

/-- Every lower bound `LB m` for `m ∈ Finset.Icc 1 k` is at most `bestLowerBound LB k`. -/
theorem le_bestLowerBound_of_mem {LB : ℕ → ℝ} {k m : ℕ} (hm : m ∈ Finset.Icc 1 k) :
    LB m ≤ bestLowerBound LB k := by
  have hk : 1 ≤ k := (Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hm).2
  simp only [bestLowerBound_def, hk, ↓reduceDIte]
  exact Finset.le_sup' LB hm

/-- For `1 ≤ k`, the current iterate's lower bound `LB k` is at most `bestLowerBound LB k`. -/
theorem le_bestLowerBound_self (LB : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    LB k ≤ bestLowerBound LB k :=
  le_bestLowerBound_of_mem (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)

/-- Upper-bound characterization of `bestLowerBound LB k` when `1 ≤ k`. -/
theorem bestLowerBound_le_iff {LB : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    bestLowerBound LB k ≤ c ↔ ∀ m ∈ Finset.Icc 1 k, LB m ≤ c := by
  simp only [bestLowerBound_def, hk, ↓reduceDIte, Finset.sup'_le_iff]

/-- Monotonicity of `bestLowerBound LB k` in the iteration count `k` for `1 ≤ k ≤ k'`. -/
theorem bestLowerBound_mono (LB : ℕ → ℝ) {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    bestLowerBound LB k ≤ bestLowerBound LB k' := by
  rw [bestLowerBound_le_iff hk]
  intro m hm
  exact le_bestLowerBound_of_mem
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hkk'⟩)

/-- One-step recurrence `bestLowerBound LB (k + 1) = max (bestLowerBound LB k) (LB (k + 1))`
for `1 ≤ k`. -/
theorem bestLowerBound_succ (LB : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    bestLowerBound LB (k + 1) = max (bestLowerBound LB k) (LB (k + 1)) := by
  have hk1 : 1 ≤ k + 1 := by omega
  refine le_antisymm ?_ (max_le (bestLowerBound_mono LB hk (Nat.le_succ k))
    (le_bestLowerBound_self LB hk1))
  rw [bestLowerBound_le_iff hk1]
  intro m hm
  rcases eq_or_lt_of_le (Finset.mem_Icc.mp hm).2 with rfl | hlt
  · exact le_max_right _ _
  · exact (le_bestLowerBound_of_mem
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, Nat.lt_succ_iff.mp hlt⟩)).trans
      (le_max_left _ _)

/-- Relative optimality gap $RG_k = (UBD_k - BLB_k) / BLB_k$ comparing an upper bound `UBD` to a
best lower bound `BLB`. All order and sign properties require `0 < BLB` or `BLB ≠ 0`. -/
noncomputable def relativeGap (UBD BLB : ℝ) : ℝ := (UBD - BLB) / BLB

theorem relativeGap_def (UBD BLB : ℝ) : relativeGap UBD BLB = (UBD - BLB) / BLB := rfl

@[simp, grind =]
theorem relativeGap_self (BLB : ℝ) : relativeGap BLB BLB = 0 := by
  simp [relativeGap_def]

/-- For nonzero `BLB ≠ 0`, `relativeGap UBD BLB = UBD / BLB - 1`. -/
theorem relativeGap_eq_div_sub_one (UBD : ℝ) {BLB : ℝ} (hBLB : BLB ≠ 0) :
    relativeGap UBD BLB = UBD / BLB - 1 := by
  rw [relativeGap_def, sub_div, div_self hBLB]

/-- When `0 < BLB` and `BLB ≤ UBD`, `relativeGap UBD BLB` is nonnegative. -/
theorem relativeGap_nonneg {UBD BLB : ℝ} (hBLB : 0 < BLB) (hle : BLB ≤ UBD) :
    0 ≤ relativeGap UBD BLB := by
  rw [relativeGap_def]
  exact div_nonneg (sub_nonneg.mpr hle) hBLB.le

/-- For nonzero `BLB ≠ 0`, `relativeGap UBD BLB = 0` holds if and only if `UBD = BLB`. -/
theorem relativeGap_eq_zero_iff {UBD BLB : ℝ} (hBLB : BLB ≠ 0) :
    relativeGap UBD BLB = 0 ↔ UBD = BLB := by
  rw [relativeGap_def, div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hBLB, Or.inl⟩

/-- For strictly positive `0 < BLB`, `0 < relativeGap UBD BLB` holds if and only if `BLB < UBD`. -/
theorem relativeGap_pos_iff {UBD BLB : ℝ} (hBLB : 0 < BLB) :
    0 < relativeGap UBD BLB ↔ BLB < UBD := by
  rw [relativeGap_def, div_pos_iff_of_pos_right hBLB, sub_pos]

end ScalarBounds

/-! ### First-order linearization lower bound and Frank-Wolfe duality gap -/

section InnerProductBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- First-order linearization lower bound
$LB_k = \inf_{y \in C} \{\Psi(f^k) + \langle g, y - f^k \rangle\}$ of $\Psi$ over a feasible set
`C` at iterate `fCurr` with gradient vector `g`. -/
noncomputable def linearizationLowerBound (C : Set V) (Ψ : V → ℝ) (g fCurr : V) : ℝ :=
  sInf ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C)

theorem linearizationLowerBound_def (C : Set V) (Ψ : V → ℝ) (g fCurr : V) :
    linearizationLowerBound C Ψ g fCurr =
      sInf ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C) := rfl

@[simp, grind =]
theorem linearizationLowerBound_singleton (Ψ : V → ℝ) (g x : V) :
    linearizationLowerBound {x} Ψ g x = Ψ x := by
  simp [linearizationLowerBound_def]

/-- On any metric-bounded set `C`, the affine linearization image
`(fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C` is bounded below. -/
theorem bddBelow_linearization_image_of_isBounded {C : Set V} (hC : Bornology.IsBounded C)
    (Ψ : V → ℝ) (g fCurr : V) :
    BddBelow ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C) := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall fCurr
  refine ⟨Ψ fCurr - ‖g‖ * max R 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hdist : ‖y - fCurr‖ ≤ max R 0 := by
    have hd : dist y fCurr ≤ R := Metric.mem_closedBall.mp (hR hy)
    rw [dist_eq_norm] at hd
    exact hd.trans (le_max_left R 0)
  have hcs : |⟪g, y - fCurr⟫_ℝ| ≤ ‖g‖ * max R 0 :=
    (abs_real_inner_le_norm g (y - fCurr)).trans
      (mul_le_mul_of_nonneg_left hdist (norm_nonneg g))
  linarith [(abs_le.mp hcs).1]

/-- Any feasible point `y ∈ C` upper-bounds `linearizationLowerBound C Ψ g fCurr` by its
first-order Taylor value `Ψ fCurr + ⟪g, y - fCurr⟫_ℝ` when the linearization image is bounded
below. -/
theorem linearizationLowerBound_le_of_mem {C : Set V} {Ψ : V → ℝ} {g fCurr y : V}
    (hbdd : BddBelow ((fun z ↦ Ψ fCurr + ⟪g, z - fCurr⟫_ℝ) '' C)) (hy : y ∈ C) :
    linearizationLowerBound C Ψ g fCurr ≤ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ :=
  csInf_le hbdd (Set.mem_image_of_mem _ hy)

/-- At a feasible iterate `fCurr ∈ C` with bounded-below linearization image,
`linearizationLowerBound C Ψ g fCurr ≤ Ψ fCurr`. -/
theorem linearizationLowerBound_le_self {C : Set V} {Ψ : V → ℝ} {g fCurr : V}
    (hbdd : BddBelow ((fun z ↦ Ψ fCurr + ⟪g, z - fCurr⟫_ℝ) '' C)) (hfCurr : fCurr ∈ C) :
    linearizationLowerBound C Ψ g fCurr ≤ Ψ fCurr := by
  simpa using linearizationLowerBound_le_of_mem hbdd hfCurr

/-- Lower-bound characterization of `linearizationLowerBound` on a nonempty feasible set `C` with
bounded-below linearization image. -/
theorem le_linearizationLowerBound_iff {C : Set V} {Ψ : V → ℝ} {g fCurr : V} {c : ℝ}
    (hC : C.Nonempty) (hbdd : BddBelow ((fun z ↦ Ψ fCurr + ⟪g, z - fCurr⟫_ℝ) '' C)) :
    c ≤ linearizationLowerBound C Ψ g fCurr ↔
      ∀ y ∈ C, c ≤ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ := by
  rw [linearizationLowerBound_def, le_csInf_iff hbdd (hC.image _), Set.forall_mem_image]

/-- Evaluated Frank-Wolfe duality gap $g^k = \langle g, f^k - s_k^{FW} \rangle$ associated with
gradient `g`, current iterate `fCurr`, and linear-subproblem vertex `sFW`. -/
def linearizationFWGap (g fCurr sFW : V) : ℝ := ⟪g, fCurr - sFW⟫_ℝ

theorem linearizationFWGap_def (g fCurr sFW : V) :
    linearizationFWGap g fCurr sFW = ⟪g, fCurr - sFW⟫_ℝ := rfl

@[simp, grind =]
theorem linearizationFWGap_self (g x : V) : linearizationFWGap g x x = 0 := by
  simp [linearizationFWGap_def]

@[simp, grind =]
theorem linearizationFWGap_zero_left (fCurr sFW : V) :
    linearizationFWGap (0 : V) fCurr sFW = 0 := by
  simp [linearizationFWGap_def]

/-- When `sFW` minimizes `y ↦ ⟪g, y⟫_ℝ` on `C` and `fCurr ∈ C`, the Frank-Wolfe gap
`linearizationFWGap g fCurr sFW` is nonnegative. -/
theorem linearizationFWGap_nonneg {C : Set V} {g fCurr sFW : V} (hfCurr : fCurr ∈ C)
    (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    0 ≤ linearizationFWGap g fCurr sFW := by
  rw [linearizationFWGap_def, inner_sub_right, sub_nonneg]
  exact hmin hfCurr

/-- **Bridge to `TauCeti.frankWolfeGap`.** When `sFW ∈ C` minimizes `y ↦ ⟪g, y⟫_ℝ` over `C`,
`linearizationFWGap g fCurr sFW` coincides with the supremum duality gap
`TauCeti.frankWolfeGap C (fun _ ↦ (innerSL ℝ g).toLinearMap) fCurr` (and is nonnegative whenever
`fCurr ∈ C`). -/
theorem linearizationFWGap_eq_frankWolfeGap {C : Set V} {g fCurr sFW : V}
    (hsFW : sFW ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    linearizationFWGap g fCurr sFW =
      TauCeti.frankWolfeGap C (fun _ ↦ (innerSL ℝ g).toLinearMap) fCurr := by
  let df : V → V →ₗ[ℝ] ℝ := fun _ ↦ (innerSL ℝ g).toLinearMap
  have hle_all : ∀ z ∈ C, df fCurr (fCurr - z) ≤ ⟪g, fCurr - sFW⟫_ℝ := fun z hz ↦ by
    have hmz : ⟪g, sFW⟫_ℝ ≤ ⟪g, z⟫_ℝ := hmin hz
    change ⟪g, fCurr - z⟫_ℝ ≤ ⟪g, fCurr - sFW⟫_ℝ
    rw [inner_sub_right, inner_sub_right]
    linarith
  have hbdd : BddAbove ((fun z ↦ df fCurr (fCurr - z)) '' C) := by
    refine ⟨⟪g, fCurr - sFW⟫_ℝ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hle_all z hz
  rw [linearizationFWGap_def]
  exact le_antisymm
    (TauCeti.le_frankWolfeGap (df := df) hbdd hsFW)
    ((TauCeti.frankWolfeGap_le_iff (df := df) ⟨sFW, hsFW⟩ hbdd).mpr hle_all)

/-- **Attained linearization lower bound.** When `sFW ∈ C` minimizes `y ↦ ⟪g, y⟫_ℝ` over `C`,
`linearizationLowerBound C Ψ g fCurr = Ψ fCurr + ⟪g, sFW - fCurr⟫_ℝ`. -/
theorem linearizationLowerBound_eq_add_inner_sub {C : Set V} (Ψ : V → ℝ) {g fCurr sFW : V}
    (hsFW : sFW ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    linearizationLowerBound C Ψ g fCurr = Ψ fCurr + ⟪g, sFW - fCurr⟫_ℝ := by
  have hge_all : ∀ y ∈ C, Ψ fCurr + ⟪g, sFW - fCurr⟫_ℝ ≤ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ :=
    fun y hy ↦ by
      have hmy : ⟪g, sFW⟫_ℝ ≤ ⟪g, y⟫_ℝ := hmin hy
      rw [inner_sub_right, inner_sub_right]
      linarith
  have hbdd : BddBelow ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C) := by
    refine ⟨Ψ fCurr + ⟪g, sFW - fCurr⟫_ℝ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hge_all y hy
  exact le_antisymm
    (linearizationLowerBound_le_of_mem hbdd hsFW)
    ((le_linearizationLowerBound_iff ⟨sFW, hsFW⟩ hbdd).mpr hge_all)

/-- **Decomposition of the linearization lower bound via the Frank-Wolfe gap.** When `sFW ∈ C`
minimizes `y ↦ ⟪g, y⟫_ℝ` over `C`,
`linearizationLowerBound C Ψ g fCurr = Ψ fCurr - linearizationFWGap g fCurr sFW`. -/
theorem linearizationLowerBound_eq_sub_fwGap {C : Set V} (Ψ : V → ℝ) {g fCurr sFW : V}
    (hsFW : sFW ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    linearizationLowerBound C Ψ g fCurr = Ψ fCurr - linearizationFWGap g fCurr sFW := by
  rw [linearizationLowerBound_eq_add_inner_sub Ψ hsFW hmin, linearizationFWGap_def,
    inner_sub_right, inner_sub_right]
  ring

/-- Adding `⟪g, fCurr - sFW⟫_ℝ` (with `fCurr - sFW` rather than `sFW - fCurr`) yields
`Ψ fCurr + linearizationFWGap g fCurr sFW`. -/
theorem add_inner_curr_sub_eq_add_fwGap (Ψ : V → ℝ) (g fCurr sFW : V) :
    Ψ fCurr + ⟪g, fCurr - sFW⟫_ℝ = Ψ fCurr + linearizationFWGap g fCurr sFW := rfl

/-- Whenever `sFW ∈ C` minimizes `y ↦ ⟪g, y⟫_ℝ` over `C` and the Frank-Wolfe gap
`linearizationFWGap g fCurr sFW` is nonzero, the flipped-sign expression
`Ψ fCurr + ⟪g, fCurr - sFW⟫_ℝ` differs from `linearizationLowerBound C Ψ g fCurr`. -/
theorem add_inner_curr_sub_ne_linearizationLowerBound {C : Set V} (Ψ : V → ℝ) {g fCurr sFW : V}
    (hsFW : sFW ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW)
    (hgap : linearizationFWGap g fCurr sFW ≠ 0) :
    Ψ fCurr + ⟪g, fCurr - sFW⟫_ℝ ≠ linearizationLowerBound C Ψ g fCurr := by
  rw [add_inner_curr_sub_eq_add_fwGap, linearizationLowerBound_eq_sub_fwGap Ψ hsFW hmin]
  intro heq
  exact hgap (by linarith)

/-! ### Convexity duality bounds and guarded relative-gap inequalities -/

/-- **First-order convexity lower bound.** If the linearization image on `C` is bounded below,
`fStar ∈ C`, and the supporting hyperplane inequality
`Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ ≤ Ψ fStar` holds, then `linearizationLowerBound C Ψ g fCurr`
bounds both `Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ` and `Ψ fStar` from below. -/
theorem linearizationLowerBound_le_of_convex {C : Set V} {Ψ : V → ℝ} {g fCurr fStar : V}
    (hbdd : BddBelow ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C))
    (hfStar : fStar ∈ C) (hconv : Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ ≤ Ψ fStar) :
    linearizationLowerBound C Ψ g fCurr ≤ Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ ∧
      linearizationLowerBound C Ψ g fCurr ≤ Ψ fStar := by
  have hle := linearizationLowerBound_le_of_mem hbdd hfStar
  exact ⟨hle, hle.trans hconv⟩

/-- **Differentiable `ConvexOn` lower bound.** If `Ψ` is convex on `C` with Fréchet derivative
`innerSL ℝ g` within `C` at `fCurr ∈ C`, and the linearization image on `C` is bounded below, then
`linearizationLowerBound C Ψ g fCurr ≤ Ψ fStar` for every `fStar ∈ C`. -/
theorem linearizationLowerBound_le_of_convexOn {C : Set V} {Ψ : V → ℝ} {g fCurr fStar : V}
    (hconv : ConvexOn ℝ C Ψ) (hfCurr : fCurr ∈ C)
    (hdf : HasFDerivWithinAt Ψ (innerSL ℝ g) C fCurr)
    (hbdd : BddBelow ((fun y ↦ Ψ fCurr + ⟪g, y - fCurr⟫_ℝ) '' C)) (hfStar : fStar ∈ C) :
    linearizationLowerBound C Ψ g fCurr ≤ Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ ∧
      linearizationLowerBound C Ψ g fCurr ≤ Ψ fStar := by
  have hloc : IsLocalMinOn (fun z ↦ Ψ z - Ψ z) C fCurr :=
    IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun _ _ ↦ by simp)
  have hsupp : Ψ fCurr + ⟪g, fStar - fCurr⟫_ℝ ≤ Ψ fStar := by
    simpa using hconv.add_le_of_isLocalMinOn_sub hfCurr hdf hloc fStar hfStar
  exact linearizationLowerBound_le_of_convex hbdd hfStar hsupp

end InnerProductBounds

section RelativeGapBounds

/-- **Best lower bound under convexity.** For `1 ≤ k`, if `LB m ≤ Ψ fStar` for all
`m ∈ Finset.Icc 1 k`, then `bestLowerBound LB k ≤ Ψ fStar`. -/
theorem bestLowerBound_le_of_convex {V : Type*} {Ψ : V → ℝ} {fStar : V} {LB : ℕ → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hLB : ∀ m ∈ Finset.Icc 1 k, LB m ≤ Ψ fStar) :
    bestLowerBound LB k ≤ Ψ fStar :=
  (bestLowerBound_le_iff hk).mpr hLB

/-- **Relative primal suboptimality bounded by the relative gap.** Whenever `0 < BLB`,
`BLB ≤ Ψ fStar`, and `Ψ fStar ≤ Ψ fNext`, the relative suboptimality
`(Ψ fNext - Ψ fStar) / Ψ fStar` is nonnegative and bounded above by
`relativeGap (upperBoundVal Ψ fNext) BLB`. -/
theorem rel_suboptimality_le_relativeGap {V : Type*} {Ψ : V → ℝ} {fNext fStar : V} {BLB : ℝ}
    (hBLB : 0 < BLB) (hLB : BLB ≤ Ψ fStar) (hOpt : Ψ fStar ≤ Ψ fNext) :
    0 ≤ (Ψ fNext - Ψ fStar) / Ψ fStar ∧
      (Ψ fNext - Ψ fStar) / Ψ fStar ≤ relativeGap (upperBoundVal Ψ fNext) BLB := by
  have hStar : 0 < Ψ fStar := hBLB.trans_le hLB
  have hNext : 0 ≤ Ψ fNext := hStar.le.trans hOpt
  refine ⟨div_nonneg (sub_nonneg.mpr hOpt) hStar.le, ?_⟩
  rw [relativeGap_def, upperBoundVal_def, div_le_div_iff₀ hStar hBLB]
  nlinarith

/-- Specialization of `rel_suboptimality_le_relativeGap` when `fStar` minimizes `Ψ` on `C` and
`fNext ∈ C`. -/
theorem rel_suboptimality_le_relativeGap_of_isMinOn {V : Type*} {C : Set V} {Ψ : V → ℝ}
    {fNext fStar : V} {BLB : ℝ} (hBLB : 0 < BLB) (hLB : BLB ≤ Ψ fStar)
    (hmin : IsMinOn Ψ C fStar) (hfNext : fNext ∈ C) :
    0 ≤ (Ψ fNext - Ψ fStar) / Ψ fStar ∧
      (Ψ fNext - Ψ fStar) / Ψ fStar ≤ relativeGap (upperBoundVal Ψ fNext) BLB :=
  rel_suboptimality_le_relativeGap hBLB hLB (hmin hfNext)

/-- **Sharpness of `0 < BLB`.** Whenever `BLB < 0 < Ψ fStar` and `Ψ fStar < Ψ fNext`, the relative
gap `relativeGap (upperBoundVal Ψ fNext) BLB` is strictly negative whereas the primal relative
suboptimality `(Ψ fNext - Ψ fStar) / Ψ fStar` is strictly positive. -/
theorem relativeGap_neg_of_bestLowerBound_neg {V : Type*} {Ψ : V → ℝ} {fNext fStar : V}
    {BLB : ℝ} (hBLB : BLB < 0) (hStar : 0 < Ψ fStar) (hNext : Ψ fStar < Ψ fNext) :
    relativeGap (upperBoundVal Ψ fNext) BLB < 0 ∧
      0 < (Ψ fNext - Ψ fStar) / Ψ fStar := by
  rw [relativeGap_def, upperBoundVal_def]
  exact ⟨div_neg_of_pos_of_neg (by linarith) hBLB, div_pos (sub_pos.mpr hNext) hStar⟩

/-- **Relative gap bounded by normalized Frank-Wolfe gap.** For `1 ≤ k`, when
`0 < bestLowerBound LB k`, `LB k = Ψ (f k) - gSeq k`, and the step does not increase the objective
(`Ψ (f (k + 1)) ≤ Ψ (f k)`), `relativeGap (upperBoundVal Ψ (f (k + 1))) (bestLowerBound LB k)` is
at most `(Ψ (f k) - LB k) / bestLowerBound LB k = gSeq k / bestLowerBound LB k`. -/
theorem relativeGap_le_fwGap_div_bestLowerBound {V : Type*} {Ψ : V → ℝ} {f : ℕ → V}
    {LB gSeq : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hBLB : 0 < bestLowerBound LB k)
    (hLB : LB k = Ψ (f k) - gSeq k) (hdesc : Ψ (f (k + 1)) ≤ Ψ (f k)) :
    relativeGap (upperBoundVal Ψ (f (k + 1))) (bestLowerBound LB k) ≤
        (Ψ (f k) - LB k) / bestLowerBound LB k ∧
      (Ψ (f k) - LB k) / bestLowerBound LB k = gSeq k / bestLowerBound LB k := by
  refine ⟨?_, by rw [hLB]; ring⟩
  rw [relativeGap_def, upperBoundVal_def]
  have hle_blb : LB k ≤ bestLowerBound LB k := le_bestLowerBound_self LB hk
  exact div_le_div_of_nonneg_right (by linarith) hBLB.le

/-- **Sharpness of the descent guard `Ψ (f (k + 1)) ≤ Ψ (f k)`.** If `0 < bestLowerBound LB k`,
`bestLowerBound LB k = LB k`, `LB k = Ψ (f k) - gSeq k`, and `Ψ (f k) < Ψ (f (k + 1))`, then
`gSeq k / bestLowerBound LB k < relativeGap (upperBoundVal Ψ (f (k + 1))) (bestLowerBound LB k)`. -/
theorem fwGap_div_bestLowerBound_lt_relativeGap_of_ascent {V : Type*} {Ψ : V → ℝ} {f : ℕ → V}
    {LB gSeq : ℕ → ℝ} {k : ℕ} (hBLB : 0 < bestLowerBound LB k)
    (heq : bestLowerBound LB k = LB k) (hLB : LB k = Ψ (f k) - gSeq k)
    (hasc : Ψ (f k) < Ψ (f (k + 1))) :
    gSeq k / bestLowerBound LB k <
      relativeGap (upperBoundVal Ψ (f (k + 1))) (bestLowerBound LB k) := by
  rw [relativeGap_def, upperBoundVal_def, div_lt_div_iff_of_pos_right hBLB]
  linarith

end RelativeGapBounds

/-! ### Beckmann traffic network specializations and positive free-flow lower bound -/

section FreeFlowLowerBound

/-- Mitradjieva-Lindberg free-flow lower bound
$f_0^{\mathrm{LB}} = \inf_{y \in C} \sum_{e \in \mathcal{E}} \bar{t}_e y_e$ on a flow set
`C ⊆ EuclideanSpace ℝ E`. -/
noncomputable def freeFlowLowerBound {E : Type*} [Fintype E] (tBar : E → ℝ)
    (C : Set (EuclideanSpace ℝ E)) : ℝ :=
  sInf ((fun y : EuclideanSpace ℝ E ↦ ∑ e : E, tBar e * y e) '' C)

theorem freeFlowLowerBound_def {E : Type*} [Fintype E] (tBar : E → ℝ)
    (C : Set (EuclideanSpace ℝ E)) :
    freeFlowLowerBound tBar C =
      sInf ((fun y : EuclideanSpace ℝ E ↦ ∑ e : E, tBar e * y e) '' C) := rfl

/-- For `0 < μ`, `freeFlowLowerBound tBar C` coincides with the first-order linearization lower
bound of `beckmannPotential tBar fBar ρ μ` at zero flow `0`. -/
theorem freeFlowLowerBound_eq_linearizationLowerBound_zero {E : Type*} [Fintype E]
    (tBar fBar : E → ℝ) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (C : Set (EuclideanSpace ℝ E)) :
    freeFlowLowerBound tBar C =
      linearizationLowerBound C (beckmannPotential tBar fBar ρ μ)
        (bprTravelTime tBar fBar ρ μ 0) 0 := by
  rw [freeFlowLowerBound_def, linearizationLowerBound_def]
  congr 1
  ext v
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
  · simp [PiLp.inner_apply, hμ, mul_comm]
  · simp [PiLp.inner_apply, hμ, mul_comm]

/-- Nonnegativity of `freeFlowLowerBound tBar C` on any nonempty `C ⊆ nonnegOrthant E` when
`∀ e, 0 ≤ tBar e`. -/
theorem freeFlowLowerBound_nonneg {E : Type*} [Fintype E] {tBar : E → ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) {C : Set (EuclideanSpace ℝ E)} (hC : C ⊆ nonnegOrthant E)
    (hne : C.Nonempty) :
    0 ≤ freeFlowLowerBound tBar C := by
  rw [freeFlowLowerBound_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (htBar e) (mem_nonnegOrthant.mp (hC hy) e)

/-- **Free-flow lower bound on the Beckmann potential.** On any subset `C ⊆ nonnegOrthant E` with
`∀ e, 0 ≤ tBar e`, `∀ e, 0 < fBar e`, `0 ≤ ρ`, and `0 < μ`, every feasible flow `fStar ∈ C`
satisfies `freeFlowLowerBound tBar C ≤ beckmannPotential tBar fBar ρ μ fStar`. -/
theorem freeFlowLowerBound_le_beckmannPotential {E : Type*} [Fintype E]
    {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {C : Set (EuclideanSpace ℝ E)} (hC : C ⊆ nonnegOrthant E)
    {fStar : EuclideanSpace ℝ E} (hfStar : fStar ∈ C) :
    freeFlowLowerBound tBar C ≤ beckmannPotential tBar fBar ρ μ fStar := by
  have hbdd : BddBelow ((fun y : EuclideanSpace ℝ E ↦ ∑ e : E, tBar e * y e) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (htBar e) (mem_nonnegOrthant.mp (hC hy) e)
  have hle_sum : freeFlowLowerBound tBar C ≤ ∑ e : E, tBar e * fStar e := by
    rw [freeFlowLowerBound_def]
    exact csInf_le hbdd (Set.mem_image_of_mem _ hfStar)
  have hsupp := beckmannPotential_ge_add_inner htBar hfBar hρ hμ
    (zero_mem_nonnegOrthant E) (hC hfStar)
  have hzero_lin : beckmannPotential tBar fBar ρ μ 0 +
      ⟪bprTravelTime tBar fBar ρ μ 0, fStar - 0⟫_ℝ = ∑ e : E, tBar e * fStar e := by
    simp [PiLp.inner_apply, hμ, mul_comm]
  linarith

/-- Running best lower bound augmented with an initial baseline `f0Bound` (in particular the
free-flow lower bound): `max f0Bound (bestLowerBound LB k)`. -/
noncomputable def augmentedBestLowerBound (f0Bound : ℝ) (LB : ℕ → ℝ) (k : ℕ) : ℝ :=
  max f0Bound (bestLowerBound LB k)

theorem augmentedBestLowerBound_def (f0Bound : ℝ) (LB : ℕ → ℝ) (k : ℕ) :
    augmentedBestLowerBound f0Bound LB k = max f0Bound (bestLowerBound LB k) := rfl

/-- The baseline `f0Bound` is at most `augmentedBestLowerBound f0Bound LB k`. -/
theorem le_augmentedBestLowerBound_left (f0Bound : ℝ) (LB : ℕ → ℝ) (k : ℕ) :
    f0Bound ≤ augmentedBestLowerBound f0Bound LB k :=
  le_max_left _ _

/-- The running maximum `bestLowerBound LB k` is at most `augmentedBestLowerBound f0Bound LB k`. -/
theorem le_augmentedBestLowerBound_right (f0Bound : ℝ) (LB : ℕ → ℝ) (k : ℕ) :
    bestLowerBound LB k ≤ augmentedBestLowerBound f0Bound LB k :=
  le_max_right _ _

/-- Whenever `0 < f0Bound`, `augmentedBestLowerBound f0Bound LB k` is strictly positive for every
`k : ℕ`. -/
theorem augmentedBestLowerBound_pos_of_pos {f0Bound : ℝ} (hf0 : 0 < f0Bound) (LB : ℕ → ℝ)
    (k : ℕ) :
    0 < augmentedBestLowerBound f0Bound LB k :=
  hf0.trans_le (le_max_left _ _)

/-- Monotonicity of `augmentedBestLowerBound f0Bound LB k` for `1 ≤ k ≤ k'`. -/
theorem augmentedBestLowerBound_mono (f0Bound : ℝ) (LB : ℕ → ℝ) {k k' : ℕ} (hk : 1 ≤ k)
    (hkk' : k ≤ k') :
    augmentedBestLowerBound f0Bound LB k ≤ augmentedBestLowerBound f0Bound LB k' :=
  max_le_max_left f0Bound (bestLowerBound_mono LB hk hkk')

end FreeFlowLowerBound

private lemma exists_mem_arrows_of_ne {V : Type*} {Q : V → V → Type*} {s t : V}
    (q : TauCeti.ArrowWalk Q s t) (hst : s ≠ t) :
    ∃ e₀ : RoadEdge Q, e₀ ∈ q.arrows := by
  cases q with
  | nil => exact False.elim (hst rfl)
  | cons q' a => exact ⟨⟨_, _, a⟩, by simp⟩

section BeckmannNetworkBounds

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- **Beckmann linearization lower bound on `edgeFlowPolytope`.** For feasible flows
`fCurr, fStar ∈ edgeFlowPolytope Q O D d`, the first-order lower bound at `fCurr` driven by
`bprTravelTime tBar fBar ρ μ fCurr` underestimates both the supporting hyperplane value at `fStar`
and `beckmannPotential tBar fBar ρ μ fStar`. -/
theorem linearizationLowerBound_beckmannPotential_le {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {fCurr fStar : EuclideanSpace ℝ (RoadEdge Q)}
    (hfCurr : fCurr ∈ edgeFlowPolytope Q O D d)
    (hfStar : fStar ∈ edgeFlowPolytope Q O D d) :
    linearizationLowerBound (edgeFlowPolytope Q O D d) (beckmannPotential tBar fBar ρ μ)
        (bprTravelTime tBar fBar ρ μ fCurr) fCurr ≤
      beckmannPotential tBar fBar ρ μ fCurr +
        ⟪bprTravelTime tBar fBar ρ μ fCurr, fStar - fCurr⟫_ℝ ∧
    linearizationLowerBound (edgeFlowPolytope Q O D d) (beckmannPotential tBar fBar ρ μ)
        (bprTravelTime tBar fBar ρ μ fCurr) fCurr ≤
      beckmannPotential tBar fBar ρ μ fStar := by
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := Q) O D d
  exact linearizationLowerBound_le_of_convex
    (bddBelow_linearization_image_of_isBounded
      (isCompact_edgeFlowPolytope (Q := Q) O D d).isBounded
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ fCurr) fCurr)
    hfStar
    (beckmannPotential_ge_add_inner htBar hfBar hρ hμ (hsub hfCurr) (hsub hfStar))

/-- **Running best lower bound on `edgeFlowPolytope`.** Along any sequence of feasible edge flows
`f m ∈ edgeFlowPolytope Q O D d` (`m ∈ Finset.Icc 1 k`, `1 ≤ k`), the running best linearization
lower bound is at most `beckmannPotential tBar fBar ρ μ fStar` for every
`fStar ∈ edgeFlowPolytope Q O D d`. -/
theorem bestLowerBound_beckmannPotential_le {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {f : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {fStar : EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hk : 1 ≤ k) (hf : ∀ m ∈ Finset.Icc 1 k, f m ∈ edgeFlowPolytope Q O D d)
    (hfStar : fStar ∈ edgeFlowPolytope Q O D d) :
    bestLowerBound
        (fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
          (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)) k ≤
      beckmannPotential tBar fBar ρ μ fStar :=
  bestLowerBound_le_of_convex (Ψ := beckmannPotential tBar fBar ρ μ) hk fun m hm ↦
    (linearizationLowerBound_beckmannPotential_le htBar hfBar hρ hμ (hf m hm) hfStar).2

/-- **Relative Beckmann suboptimality bounded by relative gap on `edgeFlowPolytope`.** When
`fStar` is a Beckmann equilibrium on `edgeFlowPolytope Q O D d` and the running best lower bound
at step `k ≥ 1` is strictly positive, the relative potential suboptimality at `f (k + 1)` is
nonnegative and bounded above by `relativeGap`. -/
theorem rel_suboptimality_beckmannPotential_le_relativeGap {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {f : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {fStar : EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hk : 1 ≤ k) (hf : ∀ m ∈ Finset.Icc 1 k, f m ∈ edgeFlowPolytope Q O D d)
    (hfNext : f (k + 1) ∈ edgeFlowPolytope Q O D d)
    (hfStar : fStar ∈ edgeFlowPolytope Q O D d)
    (hmin : IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar)
    (hBLB : 0 < bestLowerBound
      (fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
        (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)) k) :
    0 ≤ (beckmannPotential tBar fBar ρ μ (f (k + 1)) -
          beckmannPotential tBar fBar ρ μ fStar) /
        beckmannPotential tBar fBar ρ μ fStar ∧
      (beckmannPotential tBar fBar ρ μ (f (k + 1)) -
          beckmannPotential tBar fBar ρ μ fStar) /
        beckmannPotential tBar fBar ρ μ fStar ≤
      relativeGap
        (upperBoundVal (beckmannPotential tBar fBar ρ μ) (f (k + 1)))
        (bestLowerBound
          (fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
            (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)) k) :=
  rel_suboptimality_le_relativeGap_of_isMinOn hBLB
    (bestLowerBound_beckmannPotential_le htBar hfBar hρ hμ hk hf hfStar) hmin hfNext

/-- **Beckmann relative gap bounded by normalized Frank-Wolfe gap on `edgeFlowPolytope`.** When
`sFW ∈ edgeFlowPolytope Q O D d` solves the shortest-path Frank-Wolfe subproblem at `f k`,
`0 < bestLowerBound ... k`, and `beckmannPotential` does not increase from `f k` to `f (k + 1)`,
the relative gap at step `k` is bounded above by the normalized Frank-Wolfe gap. -/
theorem relativeGap_beckmannPotential_le_fwGap_div_bestLowerBound {O D : Finset V}
    {d : V × V → ℝ} {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    {f : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {sFW : EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hk : 1 ≤ k) (hsFW : sFW ∈ edgeFlowPolytope Q O D d)
    (hminFW : IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ (f k), y⟫_ℝ)
      (edgeFlowPolytope Q O D d) sFW)
    (hBLB : 0 < bestLowerBound
      (fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
        (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)) k)
    (hdesc : beckmannPotential tBar fBar ρ μ (f (k + 1)) ≤
      beckmannPotential tBar fBar ρ μ (f k)) :
    let LB := fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)
    relativeGap (upperBoundVal (beckmannPotential tBar fBar ρ μ) (f (k + 1)))
        (bestLowerBound LB k) ≤
      (beckmannPotential tBar fBar ρ μ (f k) - LB k) / bestLowerBound LB k ∧
    (beckmannPotential tBar fBar ρ μ (f k) - LB k) / bestLowerBound LB k =
      linearizationFWGap (bprTravelTime tBar fBar ρ μ (f k)) (f k) sFW / bestLowerBound LB k := by
  dsimp only
  let gSeq : ℕ → ℝ := fun m ↦
    if m = k then linearizationFWGap (bprTravelTime tBar fBar ρ μ (f k)) (f k) sFW else 0
  have hLB_eq : linearizationLowerBound (edgeFlowPolytope Q O D d)
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f k)) (f k) =
      beckmannPotential tBar fBar ρ μ (f k) - gSeq k := by
    simpa [gSeq] using linearizationLowerBound_eq_sub_fwGap
      (beckmannPotential tBar fBar ρ μ) hsFW hminFW
  simpa [gSeq] using relativeGap_le_fwGap_div_bestLowerBound hk hBLB hLB_eq hdesc

private lemma continuous_freeFlowSum (tBar : RoadEdge Q → ℝ) :
    Continuous (fun y : EuclideanSpace ℝ (RoadEdge Q) ↦ ∑ e : RoadEdge Q, tBar e * y e) := by
  classical
  have hfin : ∀ s : Finset (RoadEdge Q),
      Continuous (fun y : EuclideanSpace ℝ (RoadEdge Q) ↦ ∑ e ∈ s, tBar e * y e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert e s he ih =>
      have heq : (fun y : EuclideanSpace ℝ (RoadEdge Q) ↦ ∑ e' ∈ insert e s, tBar e' * y e') =
          fun y ↦ tBar e * y e + ∑ e' ∈ s, tBar e' * y e' :=
        funext fun _ ↦ Finset.sum_insert he
      rw [heq]
      exact (continuous_const.mul (PiLp.continuous_apply 2 _ e)).add ih
  exact hfin Finset.univ

/-- Every feasible edge flow `y ∈ edgeFlowPolytope Q O D d` incurs strictly positive free-flow cost
`0 < ∑ e, tBar e * y e` whenever `∀ e, 0 < tBar e` and some origin-destination pair
`w ∈ originDestPairs O D` with `w.1 ≠ w.2` has positive demand `0 < d w`. -/
theorem freeFlowCost_pos_of_mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {tBar : RoadEdge Q → ℝ} (htBar : ∀ e, 0 < tBar e)
    (hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w)
    {y : EuclideanSpace ℝ (RoadEdge Q)} (hy : y ∈ edgeFlowPolytope Q O D d) :
    0 < ∑ e : RoadEdge Q, tBar e * y e := by
  obtain ⟨x, hx, rfl⟩ := mem_edgeFlowPolytope.mp hy
  obtain ⟨hx_sum, hx_nn⟩ := mem_pathFlowPolytope.mp hx
  obtain ⟨w, hw_mem, hw_ne, hdw_pos⟩ := hd_pos
  let wSub : {w // w ∈ originDestPairs O D} := ⟨w, hw_mem⟩
  have hsum_pos : 0 < ∑ p ∈ TauCeti.simplePathFinset Q w.1 w.2, x ⟨wSub, p⟩ := by
    simpa [wSub, ← hx_sum wSub] using hdw_pos
  have hsum_lt : ∑ _p ∈ TauCeti.simplePathFinset Q w.1 w.2, (0 : ℝ) <
      ∑ p ∈ TauCeti.simplePathFinset Q w.1 w.2, x ⟨wSub, p⟩ := by
    simpa using hsum_pos
  obtain ⟨p₀, -, hp₀_pos⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  obtain ⟨e₀, he₀⟩ := exists_mem_arrows_of_ne p₀.1 hw_ne
  have hye₀_pos : 0 < edgeFlowMap Q O D x e₀ := by
    rw [edgeFlowMap_apply]
    have hle := Finset.single_le_sum
      (fun idx _ ↦ mul_nonneg (edgePathIncidence_nonneg e₀ idx.2) (hx_nn idx))
      (mem_odPathFinset ⟨wSub, p₀⟩)
    rw [edgePathIncidence_of_mem he₀, one_mul] at hle
    exact hp₀_pos.trans_le hle
  have hterm_pos : 0 < tBar e₀ * edgeFlowMap Q O D x e₀ := mul_pos (htBar e₀) hye₀_pos
  exact hterm_pos.trans_le (Finset.single_le_sum
    (fun e _ ↦ mul_nonneg (htBar e).le (edgeFlowPolytope_nonneg hy e)) (Finset.mem_univ e₀))

/-- **Strict positivity of `freeFlowLowerBound` on `edgeFlowPolytope`.** When `∀ e, 0 < tBar e`,
`(edgeFlowPolytope Q O D d).Nonempty`, and some origin-destination pair `w ∈ originDestPairs O D`
with distinct endpoints `w.1 ≠ w.2` has positive demand `0 < d w`, the free-flow lower bound
`freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)` is strictly positive. -/
theorem freeFlowLowerBound_pos_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {tBar : RoadEdge Q → ℝ} (htBar : ∀ e, 0 < tBar e)
    (hne : (edgeFlowPolytope Q O D d).Nonempty)
    (hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w) :
    0 < freeFlowLowerBound tBar (edgeFlowPolytope Q O D d) := by
  let φ : EuclideanSpace ℝ (RoadEdge Q) → ℝ := fun y ↦ ∑ e : RoadEdge Q, tBar e * y e
  obtain ⟨y₀, hy₀, hy₀_min⟩ := (isCompact_edgeFlowPolytope (Q := Q) O D d).exists_isMinOn hne
    (continuous_freeFlowSum tBar).continuousOn
  have hy₀_pos : 0 < φ y₀ := freeFlowCost_pos_of_mem_edgeFlowPolytope htBar hd_pos hy₀
  rw [freeFlowLowerBound_def]
  refine hy₀_pos.trans_le (le_csInf (hne.image φ) ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hy₀_min hy

/-- **Unconditional positivity and validity of `augmentedBestLowerBound` on `edgeFlowPolytope`.**
Under `∀ e, 0 < tBar e`, `∀ e, 0 < fBar e`, `0 ≤ ρ`, `0 < μ`, and positive demand between distinct
endpoints (`∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w`), for every `k ≥ 1`, every feasible
`fStar ∈ edgeFlowPolytope Q O D d`, and every lower-bound sequence satisfying
`∀ m ∈ Finset.Icc 1 k, LB m ≤ beckmannPotential tBar fBar ρ μ fStar`, the free-flow-augmented best
lower bound lies strictly in `(0, beckmannPotential tBar fBar ρ μ fStar]`. -/
theorem augmentedBestLowerBound_pos_and_le_beckmannPotential {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w)
    {fStar : EuclideanSpace ℝ (RoadEdge Q)} (hfStar : fStar ∈ edgeFlowPolytope Q O D d)
    {LB : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hLB : ∀ m ∈ Finset.Icc 1 k, LB m ≤ beckmannPotential tBar fBar ρ μ fStar) :
    0 < augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB k ∧
      augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB k ≤
        beckmannPotential tBar fBar ρ μ fStar := by
  have hf0_pos : 0 < freeFlowLowerBound tBar (edgeFlowPolytope Q O D d) :=
    freeFlowLowerBound_pos_edgeFlowPolytope htBar ⟨fStar, hfStar⟩ hd_pos
  have hf0_le : freeFlowLowerBound tBar (edgeFlowPolytope Q O D d) ≤
      beckmannPotential tBar fBar ρ μ fStar :=
    freeFlowLowerBound_le_beckmannPotential (fun e ↦ (htBar e).le) hfBar hρ hμ
      (edgeFlowPolytope_subset_nonnegOrthant O D d) hfStar
  exact ⟨augmentedBestLowerBound_pos_of_pos hf0_pos LB k,
    max_le hf0_le (bestLowerBound_le_of_convex (Ψ := beckmannPotential tBar fBar ρ μ) hk hLB)⟩

/-- Trajectory specialization of `augmentedBestLowerBound_pos_and_le_beckmannPotential` to the
Beckmann linearization lower bounds along feasible iterates `f m ∈ edgeFlowPolytope Q O D d`. -/
theorem augmentedBestLowerBound_beckmann_pos_and_le {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w)
    {f : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {fStar : EuclideanSpace ℝ (RoadEdge Q)}
    {k : ℕ} (hk : 1 ≤ k) (hf : ∀ m ∈ Finset.Icc 1 k, f m ∈ edgeFlowPolytope Q O D d)
    (hfStar : fStar ∈ edgeFlowPolytope Q O D d) :
    let LB := fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)
    0 < augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB k ∧
      augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB k ≤
        beckmannPotential tBar fBar ρ μ fStar :=
  augmentedBestLowerBound_pos_and_le_beckmannPotential htBar hfBar hρ hμ hd_pos hfStar hk
    fun m hm ↦
      (linearizationLowerBound_beckmannPotential_le
        (fun e ↦ (htBar e).le) hfBar hρ hμ (hf m hm) hfStar).2

/-- **Unconditional Beckmann relative-gap suboptimality certificate.** With positive free-flow
times and positive demand between distinct endpoints, the relative suboptimality of any feasible
`f (k + 1)` against a Beckmann equilibrium `fStar` is unconditionally bounded above by
`relativeGap` using `augmentedBestLowerBound` for every `k ≥ 1`. -/
theorem rel_suboptimality_beckmannPotential_le_augmented_relativeGap {O D : Finset V}
    {d : V × V → ℝ} {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w)
    {f : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {fStar : EuclideanSpace ℝ (RoadEdge Q)}
    {k : ℕ} (hk : 1 ≤ k) (hf : ∀ m ∈ Finset.Icc 1 k, f m ∈ edgeFlowPolytope Q O D d)
    (hfNext : f (k + 1) ∈ edgeFlowPolytope Q O D d)
    (hfStar : fStar ∈ edgeFlowPolytope Q O D d)
    (hmin : IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar) :
    let LB := fun m ↦ linearizationLowerBound (edgeFlowPolytope Q O D d)
      (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ (f m)) (f m)
    let ABLB := augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB k
    0 ≤ (beckmannPotential tBar fBar ρ μ (f (k + 1)) -
          beckmannPotential tBar fBar ρ μ fStar) /
        beckmannPotential tBar fBar ρ μ fStar ∧
      (beckmannPotential tBar fBar ρ μ (f (k + 1)) -
          beckmannPotential tBar fBar ρ μ fStar) /
        beckmannPotential tBar fBar ρ μ fStar ≤
      relativeGap (upperBoundVal (beckmannPotential tBar fBar ρ μ) (f (k + 1))) ABLB := by
  dsimp only
  obtain ⟨hpos, hle⟩ :=
    augmentedBestLowerBound_beckmann_pos_and_le htBar hfBar hρ hμ hd_pos hk hf hfStar
  exact rel_suboptimality_le_relativeGap_of_isMinOn hpos hle hmin hfNext

/-- **Augmented relative gap bounded by normalized Frank-Wolfe gap.** For `1 ≤ k`, `0 < f0Bound`,
`LB k = Ψ (f k) - gSeq k`, and `Ψ (f (k + 1)) ≤ Ψ (f k)`, `relativeGap` with
`augmentedBestLowerBound f0Bound LB k` is bounded above by
`gSeq k / augmentedBestLowerBound f0Bound LB k`. -/
theorem augmented_relativeGap_le_fwGap_div {W : Type*} {Ψ : W → ℝ} {f : ℕ → W}
    {f0Bound : ℝ} {LB gSeq : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hf0 : 0 < f0Bound)
    (hLB : LB k = Ψ (f k) - gSeq k) (hdesc : Ψ (f (k + 1)) ≤ Ψ (f k)) :
    relativeGap (upperBoundVal Ψ (f (k + 1))) (augmentedBestLowerBound f0Bound LB k) ≤
        (Ψ (f k) - LB k) / augmentedBestLowerBound f0Bound LB k ∧
      (Ψ (f k) - LB k) / augmentedBestLowerBound f0Bound LB k =
        gSeq k / augmentedBestLowerBound f0Bound LB k := by
  have hpos := augmentedBestLowerBound_pos_of_pos hf0 LB k
  have hle : LB k ≤ augmentedBestLowerBound f0Bound LB k :=
    (le_bestLowerBound_self LB hk).trans (le_augmentedBestLowerBound_right f0Bound LB k)
  refine ⟨?_, by rw [hLB]; ring⟩
  rw [relativeGap_def, upperBoundVal_def]
  exact div_le_div_of_nonneg_right (by linarith) hpos.le

end BeckmannNetworkBounds

/-! ### Concrete Beckmann witness: negative raw `LB_1` vs positive free-flow-augmented bound -/

section Witnesses

private abbrev twoLinkHomRG (u v : Fin 2) : Type := {_k : Fin 2 // u = 0 ∧ v = 1}

/-- **Concrete two-route Beckmann road-network witness (`Fin 2`, quartic BPR `μ = 1/4`,
`ρ = 15/100`).** Exhibits a parallel two-link network with unit free-flow travel times, unit
capacities, and origin-destination demand `2` on which:
1. At the feasible all-on-link-`0` flow `f₁`, the raw first-order lower bound `LB₁` is strictly
   negative (`LB₁ ≤ -46 / 25 < 0 < Ψ(fStar)`), so at `k = 1` the unaugmented `relativeGap` is
   strictly negative while the true relative suboptimality is strictly positive;
2. The Mitradjieva-Lindberg free-flow lower bound `freeFlowLowerBound` is strictly positive, so
   `augmentedBestLowerBound` lies strictly in `(0, Ψ(fStar)]` and restores the valid relative-gap
   upper bound on relative suboptimality. -/
theorem exists_beckmann_neg_lb_and_pos_augmented_fin2 :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (O D : Finset (Fin 2)) (d : Fin 2 × Fin 2 → ℝ)
      (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ)
      (f₁ fNext fStar : EuclideanSpace ℝ (RoadEdge Q)),
      ρ = 15 / 100 ∧ μ = 1 / 4 ∧
      (∀ e, 0 < tBar e) ∧ (∀ e, 0 < fBar e) ∧
      f₁ ∈ edgeFlowPolytope Q O D d ∧
      fNext ∈ edgeFlowPolytope Q O D d ∧
      fStar ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar ∧
      (let LB : ℕ → ℝ := fun _ ↦
        linearizationLowerBound (edgeFlowPolytope Q O D d)
          (beckmannPotential tBar fBar ρ μ) (bprTravelTime tBar fBar ρ μ f₁) f₁
       let Ψ := beckmannPotential tBar fBar ρ μ
       bestLowerBound LB 1 < 0 ∧
       relativeGap (upperBoundVal Ψ fNext) (bestLowerBound LB 1) < 0 ∧
       0 < (Ψ fNext - Ψ fStar) / Ψ fStar ∧
       0 < augmentedBestLowerBound (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB 1 ∧
       (Ψ fNext - Ψ fStar) / Ψ fStar ≤
         relativeGap (upperBoundVal Ψ fNext)
           (augmentedBestLowerBound
             (freeFlowLowerBound tBar (edgeFlowPolytope Q O D d)) LB 1)) := by
  classical
  let O : Finset (Fin 2) := {0}
  let D : Finset (Fin 2) := {1}
  let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 2
  let a₀ : twoLinkHomRG 0 1 := ⟨0, rfl, rfl⟩
  let a₁ : twoLinkHomRG 0 1 := ⟨1, rfl, rfl⟩
  let e₀ : RoadEdge twoLinkHomRG := ⟨0, 1, a₀⟩
  let e₁ : RoadEdge twoLinkHomRG := ⟨0, 1, a₁⟩
  let tBar : RoadEdge twoLinkHomRG → ℝ := fun _ ↦ 1
  let fBar : RoadEdge twoLinkHomRG → ℝ := fun _ ↦ 1
  have htBar : ∀ e, 0 < tBar e := fun _ ↦ zero_lt_one
  have hfBar : ∀ e, 0 < fBar e := fun _ ↦ zero_lt_one
  let w₀ : {w // w ∈ originDestPairs O D} := ⟨(0, 1), by simp [O, D]⟩
  have hroute : ∀ p : TauCeti.SimplePath twoLinkHomRG 0 1,
      (fun idx : ODPathIndex twoLinkHomRG O D ↦ if idx = ⟨w₀, p⟩ then (2 : ℝ) else 0) ∈
        pathFlowPolytope twoLinkHomRG O D d := fun p ↦ by
    refine ⟨fun w ↦ ?_, fun _ ↦ by dsimp only; split_ifs <;> norm_num⟩
    have hw : w = w₀ := Subtype.ext (by
      rcases Finset.mem_product.mp w.2 with ⟨h1, h2⟩
      exact Prod.ext (Finset.mem_singleton.mp h1) (Finset.mem_singleton.mp h2))
    subst hw
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
    rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset twoLinkHomRG 0 1) p]
    simp [d]
  let p₀ : TauCeti.SimplePath twoLinkHomRG 0 1 := TauCeti.SimplePath.single a₀ (by decide)
  let p₁ : TauCeti.SimplePath twoLinkHomRG 0 1 := TauCeti.SimplePath.single a₁ (by decide)
  let x₀ : ODPathIndex twoLinkHomRG O D → ℝ := fun idx ↦ if idx = ⟨w₀, p₀⟩ then 2 else 0
  let x₁ : ODPathIndex twoLinkHomRG O D → ℝ := fun idx ↦ if idx = ⟨w₀, p₁⟩ then 2 else 0
  let f₁ : EuclideanSpace ℝ (RoadEdge twoLinkHomRG) := edgeFlowMap twoLinkHomRG O D x₀
  let s₁ : EuclideanSpace ℝ (RoadEdge twoLinkHomRG) := edgeFlowMap twoLinkHomRG O D x₁
  have hf₁_mem : f₁ ∈ edgeFlowPolytope twoLinkHomRG O D d :=
    Set.mem_image_of_mem _ (hroute p₀)
  have hs₁_mem : s₁ ∈ edgeFlowPolytope twoLinkHomRG O D d :=
    Set.mem_image_of_mem _ (hroute p₁)
  have hf₁_e₀ : f₁ e₀ = 2 := by
    dsimp only [f₁]
    rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₀⟩
      (fun idx _ hne ↦ by simp [x₀, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
    have hmem : e₀ ∈ p₀.1.arrows := by simp [p₀, e₀]
    simp [x₀, hmem]
  have hf₁_e₁ : f₁ e₁ = 0 := by
    dsimp only [f₁]
    rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₀⟩
      (fun idx _ hne ↦ by simp [x₀, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
    have hnot : e₁ ∉ p₀.1.arrows := by simp [p₀, e₁, a₀, a₁]
    simp [x₀, hnot]
  have hs₁_e₀ : s₁ e₀ = 0 := by
    dsimp only [s₁]
    rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₁⟩
      (fun idx _ hne ↦ by simp [x₁, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
    have hnot : e₀ ∉ p₁.1.arrows := by simp [p₁, e₀, a₀, a₁]
    simp [x₁, hnot]
  have hs₁_e₁ : s₁ e₁ = 2 := by
    dsimp only [s₁]
    rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₁⟩
      (fun idx _ hne ↦ by simp [x₁, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
    have hmem : e₁ ∈ p₁.1.arrows := by simp [p₁, e₁]
    simp [x₁, hmem]
  have huniv : (Finset.univ : Finset (RoadEdge twoLinkHomRG)) = {e₀, e₁} := by
    ext ⟨u, v, k, hu, hv⟩
    subst hu; subst hv
    fin_cases k <;> simp [e₀, e₁, a₀, a₁]
  have he_ne : e₀ ≠ e₁ := by simp [e₀, e₁, a₀, a₁]
  have hlin_val : beckmannPotential tBar fBar (15 / 100) (1 / 4) f₁ +
      ⟪bprTravelTime tBar fBar (15 / 100) (1 / 4) f₁, s₁ - f₁⟫_ℝ = -46 / 25 := by
    rw [beckmannPotential_def, PiLp.inner_apply, huniv, Finset.sum_pair he_ne,
      Finset.sum_pair he_ne]
    simp only [tBar, fBar, hf₁_e₀, hf₁_e₁, hs₁_e₀, hs₁_e₁, beckmannEdgePotential_zero,
      bprTravelTime_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    rw [beckmannEdgePotential_eq zero_lt_one (by norm_num) (by norm_num : (0 : ℝ) ≤ 2),
      bprEdgeCost_def, bprEdgeCost_zero (by norm_num : (0 : ℝ) < 1 / 4)]
    have hp5 : ((2 : ℝ) / 1) ^ ((1 : ℝ) + 1 / (1 / 4)) = 32 := by
      rw [show (1 : ℝ) + 1 / (1 / 4) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hp4 : ((2 : ℝ) / 1) ^ ((1 : ℝ) / (1 / 4)) = 16 := by
      rw [show (1 : ℝ) / (1 / 4) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hp5, hp4]
    norm_num
  have hLB_neg : linearizationLowerBound (edgeFlowPolytope twoLinkHomRG O D d)
      (beckmannPotential tBar fBar (15 / 100) (1 / 4))
      (bprTravelTime tBar fBar (15 / 100) (1 / 4) f₁) f₁ < 0 := by
    have hle := linearizationLowerBound_le_of_mem
      (bddBelow_linearization_image_of_isBounded
        (isCompact_edgeFlowPolytope (Q := twoLinkHomRG) O D d).isBounded
        (beckmannPotential tBar fBar (15 / 100) (1 / 4))
        (bprTravelTime tBar fBar (15 / 100) (1 / 4) f₁) f₁) hs₁_mem
    linarith
  have hd_reach : ∀ w ∈ originDestPairs O D,
      0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk twoLinkHomRG w.1 w.2)) := fun w hw ↦ by
    rcases Finset.mem_product.mp hw with ⟨hwO, hwD⟩
    rw [Finset.mem_singleton.mp hwO, Finset.mem_singleton.mp hwD]
    exact ⟨by norm_num [d], fun _ ↦ ⟨(TauCeti.ArrowWalk.nil 0).cons a₀⟩⟩
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ := exists_isMinOn_beckmannPotential_edgeFlowPolytope
    (tBar := tBar) (ρ := 15 / 100) (μ := 1 / 4) hfBar (by norm_num) hd_reach
  have hf_ne_s : f₁ ≠ s₁ := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (RoadEdge twoLinkHomRG) ↦ z e₀) h
    linarith [hf₁_e₀, hs₁_e₀]
  have hex_next : ∃ fNext ∈ edgeFlowPolytope twoLinkHomRG O D d, fNext ≠ fStar := by
    by_cases h1 : f₁ = fStar
    · exact ⟨s₁, hs₁_mem, fun h2 ↦ hf_ne_s (h1.trans h2.symm)⟩
    · exact ⟨f₁, hf₁_mem, h1⟩
  obtain ⟨fNext, hfNext_mem, hfNext_ne⟩ := hex_next
  have hsub := edgeFlowPolytope_subset_nonnegOrthant (Q := twoLinkHomRG) O D d
  have hPsi_lt : beckmannPotential tBar fBar (15 / 100) (1 / 4) fStar <
      beckmannPotential tBar fBar (15 / 100) (1 / 4) fNext := by
    have hvi := (isMinOn_beckmannPotential_iff_variational
      (fun e ↦ (htBar e).le) hfBar (by norm_num) (by norm_num)
      hsub (convex_edgeFlowPolytope O D d) hfStar_mem).mp hfStar_min fNext hfNext_mem
    have hstrict := beckmannPotential_gt_add_inner_of_ne htBar hfBar
      (by norm_num : (0 : ℝ) < 15 / 100) (by norm_num : (0 : ℝ) < 1 / 4)
      (hsub hfStar_mem) (hsub hfNext_mem) hfNext_ne.symm
    linarith
  have hd_pos : ∃ w ∈ originDestPairs O D, w.1 ≠ w.2 ∧ 0 < d w :=
    ⟨(0, 1), by simp [O, D], by decide, by norm_num [d]⟩
  let LB : ℕ → ℝ := fun _ ↦ linearizationLowerBound (edgeFlowPolytope twoLinkHomRG O D d)
    (beckmannPotential tBar fBar (15 / 100) (1 / 4))
    (bprTravelTime tBar fBar (15 / 100) (1 / 4) f₁) f₁
  have hBLB_neg : bestLowerBound LB 1 < 0 := by simpa [LB] using hLB_neg
  obtain ⟨hABLB_pos, hABLB_le⟩ := augmentedBestLowerBound_beckmann_pos_and_le
    htBar hfBar (by norm_num : (0 : ℝ) ≤ 15 / 100) (by norm_num : (0 : ℝ) < 1 / 4) hd_pos
    (f := fun m ↦ if m = 1 then f₁ else fNext) le_rfl
    (fun m hm ↦ by
      have hm1 : m = 1 := by simpa using hm
      simp [hm1, hf₁_mem])
    hfStar_mem
  have hStar_pos : 0 < beckmannPotential tBar fBar (15 / 100) (1 / 4) fStar :=
    hABLB_pos.trans_le hABLB_le
  have hneg_pair := relativeGap_neg_of_bestLowerBound_neg hBLB_neg hStar_pos hPsi_lt
  have haug_bound := rel_suboptimality_le_relativeGap_of_isMinOn
    (fNext := fNext) hABLB_pos hABLB_le hfStar_min hfNext_mem
  have hLB_eq : (fun m ↦ linearizationLowerBound (edgeFlowPolytope twoLinkHomRG O D d)
      (beckmannPotential tBar fBar (15 / 100) (1 / 4))
      (bprTravelTime tBar fBar (15 / 100) (1 / 4) (if m = 1 then f₁ else fNext))
      (if m = 1 then f₁ else fNext)) = fun m ↦
        if m = 1 then LB 1 else
          linearizationLowerBound (edgeFlowPolytope twoLinkHomRG O D d)
            (beckmannPotential tBar fBar (15 / 100) (1 / 4))
            (bprTravelTime tBar fBar (15 / 100) (1 / 4) fNext) fNext := by
    ext m; split_ifs <;> rfl
  have hABLB_eq : augmentedBestLowerBound
      (freeFlowLowerBound tBar (edgeFlowPolytope twoLinkHomRG O D d))
      (fun m ↦ linearizationLowerBound (edgeFlowPolytope twoLinkHomRG O D d)
        (beckmannPotential tBar fBar (15 / 100) (1 / 4))
        (bprTravelTime tBar fBar (15 / 100) (1 / 4) (if m = 1 then f₁ else fNext))
        (if m = 1 then f₁ else fNext)) 1 =
      augmentedBestLowerBound
        (freeFlowLowerBound tBar (edgeFlowPolytope twoLinkHomRG O D d)) LB 1 := by
    simp [augmentedBestLowerBound_def, bestLowerBound_one, LB]
  rw [hABLB_eq] at hABLB_pos haug_bound
  exact ⟨twoLinkHomRG, inferInstance, O, D, d, tBar, fBar, 15 / 100, 1 / 4,
    f₁, fNext, fStar, rfl, rfl, htBar, hfBar, hf₁_mem, hfNext_mem, hfStar_mem, hfStar_min,
    hBLB_neg, hneg_pair.1, hneg_pair.2, hABLB_pos, haug_bound.2⟩

end Witnesses

end Papers.arxiv_2403_04863
