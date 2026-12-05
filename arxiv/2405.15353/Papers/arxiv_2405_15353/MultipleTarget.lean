module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2405_15353.Approximation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.BubbleSortInduction
import Mathlib.Tactic.Positivity

/-!
# The Multiple Target Approach and General Sharing Moves

Formalization of the single-source multiple-target feasibility method, the main upper bound for
tea-sharing on connected graphs, and the direct general-sharing proof via integer intervals from
J. P. Gollin, K. Hendrey, H. Huang, T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu,
*Sharing tea on a graph* (`arXiv:2405.15353v2`).

All declarations live in `namespace Papers.arxiv_2405_15353

open SimpleGraph`.

## Main declarations

- **Distance ratios, products, and $r$-feasibility**:
  - `distRatio`: reachability-guarded distance ratio
    $\frac{d_G(r, x)}{d_G(r, x) + 1} \in [0, 1]$ (evaluating to `1` when `x` is not reachable from
    `r`, avoiding the `0` junk value of `dist` on disconnected pairs).
  - `distProd`: finite-subset distance-ratio product
    $\rho(S) = \prod_{x \in S} \frac{d_G(r, x)}{d_G(r, x) + 1}$.
  - `IsFeasible`: extended-nonnegative $r$-feasibility condition
    $w(S) \le w(G) (1 - \rho(S))$ for all finite subsets $S \subseteq V$, valid unconditionally on
    finite and infinite graphs without summability side-conditions.
  - `isFeasible_unitWeight`: $\mathds{1}_{\{r\}}$ is $r$-feasible on any simple graph.
  - `IsFeasible.apply_le_div_dist_add_one`: single-vertex specialization bounding
    $w(v) \le \frac{w(G)}{d_G(r, v) + 1}$ on connected graphs when $w(G) < \infty$.
- **Edge-sharing preservation and main edge-reachability upper bound**:
  - `IsFeasible.of_isEdgeSharingStep`, `IsFeasible.of_isEdgeShareReachable`:
    edge-sharing moves preserve $r$-feasibility on any connected graph (finite or infinite).
  - `weight_le_one_div_dist_add_one_of_isEdgeShareReachable`: every distribution
    edge-reachable from $\mathds{1}_{\{r\}}$ on a connected graph satisfies
    $w(v) \le \frac{1}{d_G(r, v) + 1}$.
- **Integer intervals, general sharing moves, and tightness**:
  - `IsIntInterval`, `IsNatInterval`: integer and natural-number intervals
    $[a, b]$.
  - `isIntInterval_image_dist_of_isSharingSet`: distances from any vertex `r` to a
    sharing set on a connected graph form an integer interval.
  - `int_interval_prod_ineq`: product inequality on integer intervals underlying general
    sharing preservation.
  - `IsFeasible.of_isSharingStep`, `IsFeasible.of_isShareReachable`:
    general sharing moves directly preserve $r$-feasibility on any connected graph.
  - `weight_le_one_div_dist_add_one_of_isShareReachable` and
    `weight_le_one_div_dist_add_one_of_isShareReachable_via_approx`: both the direct
    combinatorial proof and the edge-approximation proof that every distribution reachable from
    $\mathds{1}_{\{r\}}$ satisfies $w(v) \le \frac{1}{d_G(r, v) + 1}$.
  - `exists_isSharingStep_unitWeight_eq_one_div_dist_add_one` and
    `maxWeight_unitWeight_eq_one_div_dist_add_one`: sharing along a shortest path from
    `r` to `v` achieves $\frac{1}{d_G(r, v) + 1}$ in a single move, establishing
    $\sup_{w \in \mathcal{R}(\mathds{1}_{\{r\}})} w(v) = \frac{1}{d_G(r, v) + 1}$ on every connected
    graph.

## Source correspondence

- `arXivVersion2.tex`:
  - §1 Introduction (`\label{thm:main}`, `lines 295–328`):
    `weight_le_one_div_dist_add_one_of_isEdgeShareReachable`,
    `weight_le_one_div_dist_add_one_of_isShareReachable`,
    `weight_le_one_div_dist_add_one_of_isShareReachable_via_approx`,
    `exists_isSharingStep_unitWeight_eq_one_div_dist_add_one`,
    `maxWeight_unitWeight_eq_one_div_dist_add_one`.
  - §2 The multiple target approach (`\label{eq:set}`, `lines 359–410`):
    `distRatio`, `distProd`, `IsFeasible`,
    `isFeasible_unitWeight`, `IsFeasible.of_isEdgeSharingStep`,
    `IsFeasible.of_isEdgeShareReachable`.
  - Appendix A (`\label{lem:ineq}`, `lines 1131–1230`):
    `IsIntInterval`, `isIntInterval_image_dist_of_isSharingSet`,
    `int_interval_prod_ineq`, `IsFeasible.of_isSharingStep`,
    `IsFeasible.of_isShareReachable`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Distance Ratio Product and $r$-Feasibility -/

section Feasibility

variable {V : Type*}

/-- Reachability-guarded distance ratio $\frac{d_G(r, x)}{d_G(r, x) + 1} \in [0, 1]$ when `x` is
reachable from `r` in `G`, and `1` when `x` is not reachable from `r` (avoiding the `0` junk value
of `Papers.arxiv_2405_15353.dist` on unreachable vertex pairs). -/
noncomputable def distRatio (G : SimpleGraph V) (r x : V) : ℝ := by
  classical
  exact if Reachable G r x then (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1) else 1

lemma distRatio_def (G : SimpleGraph V) (r x : V) [Decidable (Reachable G r x)] :
    distRatio G r x = if Reachable G r x then (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1) else 1 := by
  unfold distRatio; congr!

lemma distRatio_of_reachable {G : SimpleGraph V} {r x : V} (h : Reachable G r x) :
    distRatio G r x = (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1) := by
  unfold distRatio; split_ifs; rfl

lemma distRatio_of_not_reachable {G : SimpleGraph V} {r x : V} (h : ¬ Reachable G r x) :
    distRatio G r x = 1 := by
  unfold distRatio; split_ifs; rfl

/-- On a connected graph `G`, `distRatio G r x` equals `(G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1)`
for all `r, x : V`. -/
@[simp]
lemma Connected.distRatio_eq {G : SimpleGraph V} (hG : Connected G) (r x : V) :
    distRatio G r x = (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1) :=
  distRatio_of_reachable (hG r x)

@[simp, grind =]
lemma distRatio_self (G : SimpleGraph V) (r : V) : distRatio G r r = 0 := by
  rw [distRatio_of_reachable (Reachable.refl r), dist_self]
  simp

lemma distRatio_nonneg (G : SimpleGraph V) (r x : V) : 0 ≤ distRatio G r x := by
  by_cases h : Reachable G r x
  · rw [distRatio_of_reachable h]; positivity
  · rw [distRatio_of_not_reachable h]; positivity

lemma distRatio_le_one (G : SimpleGraph V) (r x : V) : distRatio G r x ≤ 1 := by
  by_cases h : Reachable G r x
  · rw [distRatio_of_reachable h]
    have hden : (0 : ℝ) < (G.dist r x : ℝ) + 1 := by positivity
    exact (div_le_one hden).mpr (by linarith)
  · rw [distRatio_of_not_reachable h]

lemma Reachable.distRatio_lt_one {G : SimpleGraph V} {r x : V} (h : Reachable G r x) :
    distRatio G r x < 1 := by
  rw [distRatio_of_reachable h]
  have hden : (0 : ℝ) < (G.dist r x : ℝ) + 1 := by positivity
  exact (div_lt_one hden).mpr (lt_add_one _)

/-- On a connected graph `G`, `distRatio G r x < 1` for every vertex `x`. -/
lemma Connected.distRatio_lt_one {G : SimpleGraph V} (hG : Connected G) (r x : V) :
    distRatio G r x < 1 :=
  Reachable.distRatio_lt_one (hG r x)

lemma distRatio_pos_of_ne {G : SimpleGraph V} {r x : V} (h : x ≠ r) :
    0 < distRatio G r x := by
  by_cases hr : Reachable G r x
  · rw [distRatio_of_reachable hr]
    have hd : 0 < G.dist r x := hr.pos_dist_of_ne h.symm
    have hdr : (0 : ℝ) < (G.dist r x : ℝ) := by exact_mod_cast hd
    positivity
  · rw [distRatio_of_not_reachable hr]; positivity

/-- Finite-subset distance-ratio product
$\rho(S) = \prod_{x \in S} \mathrm{distRatio}_G(r, x) \in [0, 1]$. -/
noncomputable def distProd (G : SimpleGraph V) (r : V) (S : Finset V) : ℝ :=
  ∏ x ∈ S, distRatio G r x

lemma distProd_def (G : SimpleGraph V) (r : V) (S : Finset V) :
    distProd G r S = ∏ x ∈ S, distRatio G r x := rfl

@[simp, grind =]
lemma distProd_empty (G : SimpleGraph V) (r : V) : distProd G r ∅ = 1 :=
  Finset.prod_empty

@[simp, grind =]
lemma distProd_singleton (G : SimpleGraph V) (r x : V) :
    distProd G r {x} = distRatio G r x :=
  Finset.prod_singleton _ x

lemma distProd_insert [DecidableEq V] (G : SimpleGraph V) (r : V) {x : V} {S : Finset V}
    (hx : x ∉ S) : distProd G r (insert x S) = distRatio G r x * distProd G r S :=
  Finset.prod_insert hx

lemma distProd_union_disjoint [DecidableEq V] (G : SimpleGraph V) (r : V) {S₁ S₂ : Finset V}
    (h : Disjoint S₁ S₂) :
    distProd G r (S₁ ∪ S₂) = distProd G r S₁ * distProd G r S₂ :=
  Finset.prod_union h

lemma distProd_eq_zero_of_mem {G : SimpleGraph V} {r : V} {S : Finset V} (hr : r ∈ S) :
    distProd G r S = 0 :=
  Finset.prod_eq_zero hr (distRatio_self G r)

lemma distProd_nonneg (G : SimpleGraph V) (r : V) (S : Finset V) : 0 ≤ distProd G r S :=
  Finset.prod_nonneg fun x _ ↦ distRatio_nonneg G r x

lemma distProd_le_one (G : SimpleGraph V) (r : V) (S : Finset V) : distProd G r S ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [distProd_insert G r ha]
    have h1 := distRatio_nonneg G r a
    have h2 := distRatio_le_one G r a
    have h3 := distProd_nonneg G r s
    nlinarith

lemma distProd_pos_of_notMem {G : SimpleGraph V} {r : V} {S : Finset V} (hr : r ∉ S) :
    0 < distProd G r S :=
  Finset.prod_pos fun _ hx ↦ distRatio_pos_of_ne (fun hxr ↦ hr (hxr ▸ hx))

/-- On a connected graph `G`, `distProd G r S` equals
`∏ x ∈ S, (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1)`. -/
lemma Connected.distProd_eq {G : SimpleGraph V} (hG : Connected G) (r : V) (S : Finset V) :
    distProd G r S = ∏ x ∈ S, (G.dist r x : ℝ) / ((G.dist r x : ℝ) + 1) :=
  Finset.prod_congr rfl fun x _ ↦ Connected.distRatio_eq hG r x

lemma Connected.distProd_lt_one_of_nonempty {G : SimpleGraph V} (hG : Connected G) (r : V)
    {S : Finset V} (hS : S.Nonempty) : distProd G r S < 1 := by
  classical
  obtain ⟨a, ha⟩ := hS
  rw [← Finset.insert_erase ha, distProd_insert G r (Finset.notMem_erase a S)]
  have h1 : distRatio G r a < 1 := Connected.distRatio_lt_one hG r a
  have h2 : 0 ≤ distRatio G r a := distRatio_nonneg G r a
  have h3 : distProd G r (S.erase a) ≤ 1 := distProd_le_one G r (S.erase a)
  have h4 : 0 ≤ distProd G r (S.erase a) := distProd_nonneg G r (S.erase a)
  nlinarith

/-- A weight distribution `w : V → ℝ≥0` is $r$-feasible on `G` if
$w(S) \le w(G) (1 - \rho(S))$ in `[0, ∞]` for every finite subset `S : Finset V`, where
`w(G) = totalWeightENNReal w` avoids any non-summable `tsum = 0` junk value on infinite graphs. -/
def IsFeasible (G : SimpleGraph V) (r : V) (w : V → ℝ≥0) : Prop :=
  ∀ S : Finset V,
    ((finsetWeight w S : ℝ≥0) : ℝ≥0∞) ≤ totalWeightENNReal w * ENNReal.ofReal (1 - distProd G r S)

lemma isFeasible_def (G : SimpleGraph V) (r : V) (w : V → ℝ≥0) :
    IsFeasible G r w ↔ ∀ S : Finset V,
      ((finsetWeight w S : ℝ≥0) : ℝ≥0∞) ≤
        totalWeightENNReal w * ENNReal.ofReal (1 - distProd G r S) := Iff.rfl

@[grind =]
lemma isFeasible_iff {G : SimpleGraph V} {r : V} {w : V → ℝ≥0} :
    IsFeasible G r w ↔ ∀ S : Finset V,
      ((finsetWeight w S : ℝ≥0) : ℝ≥0∞) ≤
        totalWeightENNReal w * ENNReal.ofReal (1 - distProd G r S) := Iff.rfl

/-- When `totalWeightENNReal w ≠ ⊤`, $r$-feasibility is equivalent to the real-valued inequality
`(finsetWeight w S : ℝ) ≤ (totalWeightENNReal w).toReal * (1 - distProd G r S)` for all finite
subsets `S`. -/
theorem isFeasible_iff_of_totalWeightENNReal_ne_top {G : SimpleGraph V} {r : V} {w : V → ℝ≥0}
    (hw : totalWeightENNReal w ≠ ⊤) :
    IsFeasible G r w ↔
      ∀ S : Finset V,
        (finsetWeight w S : ℝ) ≤ (totalWeightENNReal w).toReal * (1 - distProd G r S) := by
  rw [isFeasible_iff]
  refine forall_congr' fun S ↦ ?_
  have h1 : 0 ≤ 1 - distProd G r S := sub_nonneg.mpr (distProd_le_one G r S)
  have hlhs : ((finsetWeight w S : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (finsetWeight w S : ℝ) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hrhs : totalWeightENNReal w * ENNReal.ofReal (1 - distProd G r S) =
      ENNReal.ofReal ((totalWeightENNReal w).toReal * (1 - distProd G r S)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw]
  rw [hlhs, hrhs]
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg h1)

/-- On a finite vertex type `V`, $r$-feasibility is equivalent to the real-valued inequality
`(finsetWeight w S : ℝ) ≤ (finsetWeight w Finset.univ : ℝ) * (1 - distProd G r S)` for all
`S : Finset V`. -/
theorem isFeasible_iff_fintype [Fintype V] {G : SimpleGraph V} {r : V} {w : V → ℝ≥0} :
    IsFeasible G r w ↔
      ∀ S : Finset V,
        (finsetWeight w S : ℝ) ≤ (finsetWeight w Finset.univ : ℝ) * (1 - distProd G r S) := by
  rw [isFeasible_iff_of_totalWeightENNReal_ne_top (totalWeightENNReal_ne_top_of_finite w),
    totalWeightENNReal_fintype, ENNReal.coe_toReal]

@[simp]
lemma isFeasible_zero (G : SimpleGraph V) (r : V) : IsFeasible G r 0 := by
  intro S
  simp

lemma IsFeasible.smul {G : SimpleGraph V} {r : V} {w : V → ℝ≥0} (hw : IsFeasible G r w)
    (c : ℝ≥0) : IsFeasible G r (c • w) := by
  intro S
  rw [finsetWeight_smul, ENNReal.coe_mul, totalWeightENNReal_smul, mul_assoc]
  exact mul_le_mul_right (hw S) (c : ℝ≥0∞)

/-- The unit weight distribution $\mathds{1}_{\{r\}}$ is $r$-feasible on any simple graph `G`
(connected or disconnected, finite or infinite). -/
theorem isFeasible_unitWeight (G : SimpleGraph V) (r : V) : IsFeasible G r (unitWeight r) := by
  intro S
  rw [totalWeightENNReal_unitWeight, one_mul]
  by_cases hr : r ∈ S
  · rw [finsetWeight_unitWeight_of_mem hr, distProd_eq_zero_of_mem hr, sub_zero]
    simp
  · rw [finsetWeight_unitWeight_of_notMem hr]
    simp

/-- On a connected graph `G`, if `w` is $r$-feasible and has finite total weight, then
`(w v : ℝ) ≤ (totalWeightENNReal w).toReal / ((G.dist r v : ℝ) + 1)` for every vertex `v`. -/
theorem IsFeasible.apply_le_div_dist_add_one {G : SimpleGraph V} (hG : Connected G) {r : V}
    {w : V → ℝ≥0} (hw : IsFeasible G r w) (htot : totalWeightENNReal w ≠ ⊤) (v : V) :
    (w v : ℝ) ≤ (totalWeightENNReal w).toReal / ((G.dist r v : ℝ) + 1) := by
  have hS := (isFeasible_iff_of_totalWeightENNReal_ne_top htot).mp hw {v}
  rw [finsetWeight_singleton, distProd_singleton, Connected.distRatio_eq hG] at hS
  have hden : (0 : ℝ) < (G.dist r v : ℝ) + 1 := by positivity
  have h1 : 1 - (G.dist r v : ℝ) / ((G.dist r v : ℝ) + 1) = 1 / ((G.dist r v : ℝ) + 1) := by
    field_simp; ring
  rw [h1, mul_one_div] at hS
  exact hS

end Feasibility

/-! ### 2. Edge-Sharing Preservation and Main Edge-Reachability Upper Bound -/

section EdgeReachability

variable {V : Type*}

private lemma edge_ratio_ineq {a b : ℕ} (hab : |(a : ℤ) - (b : ℤ)| ≤ 1) :
    2 * ((a : ℝ) / ((a : ℝ) + 1)) ≤
      1 + ((a : ℝ) / ((a : ℝ) + 1)) * ((b : ℝ) / ((b : ℝ) + 1)) := by
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hab_pos : (0 : ℝ) < ((a : ℝ) + 1) * ((b : ℝ) + 1) := mul_pos ha1 hb1
  have hab' := abs_le.mp hab
  have hdiff : 1 + ((a : ℝ) / ((a : ℝ) + 1)) * ((b : ℝ) / ((b : ℝ) + 1)) -
      2 * ((a : ℝ) / ((a : ℝ) + 1)) =
      ((1 : ℝ) + (b : ℝ) - (a : ℝ)) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
    field_simp
    ring
  have hnum_int : (0 : ℤ) ≤ 1 + (b : ℤ) - (a : ℤ) := by omega
  have hnum : (0 : ℝ) ≤ (1 : ℝ) + (b : ℝ) - (a : ℝ) := by exact_mod_cast hnum_int
  linarith [div_nonneg hnum hab_pos.le]

private lemma abs_dist_sub_le_one_of_adj {G : SimpleGraph V} (r : V) {x y : V} (hadj : G.Adj x y) :
    |(G.dist r x : ℤ) - (G.dist r y : ℤ)| ≤ 1 := by
  rw [abs_le]
  rcases hadj.diff_dist_adj (u := r) with h | h | h <;> omega

private lemma finsetWeight_shareOn_pair_of_mem_of_notMem [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (w : V → ℝ≥0) {S : Finset V} (hx : x ∈ S) (hy : y ∉ S) :
    (finsetWeight (shareOn {x, y} w) S : ℝ) =
      ((finsetWeight w (S.erase x) : ℝ) + (finsetWeight w (insert y S) : ℝ)) / 2 := by
  have h1 : (finsetWeight (shareOn {x, y} w) S : ℝ) =
      (shareOn {x, y} w x : ℝ) + ∑ z ∈ S.erase x, (shareOn {x, y} w z : ℝ) := by
    rw [coe_finsetWeight, ← Finset.add_sum_erase S _ hx]
  have herase : ∑ z ∈ S.erase x, (shareOn {x, y} w z : ℝ) = ∑ z ∈ S.erase x, (w z : ℝ) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    have hzy : z ≠ y := fun h ↦ hy (h ▸ (Finset.mem_erase.mp hz).2)
    rw [shareOn_pair_of_ne hzx hzy]
  have h2 : (finsetWeight w (S.erase x) : ℝ) = ∑ z ∈ S.erase x, (w z : ℝ) := coe_finsetWeight _ _
  have h3 : (finsetWeight w (insert y S) : ℝ) =
      (w y : ℝ) + ((w x : ℝ) + ∑ z ∈ S.erase x, (w z : ℝ)) := by
    rw [finsetWeight_insert hy, NNReal.coe_add, coe_finsetWeight, ← Finset.add_sum_erase S _ hx]
  rw [h1, herase, shareOn_pair_left hxy, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, h2, h3]
  ring

private lemma isFeasible_shareOn_pair_of_mem_of_notMem {G : SimpleGraph V} (hG : Connected G)
    {r x y : V} (hadj : G.Adj x y) {w₀ : V → ℝ≥0} (hw₀ : IsFeasible G r w₀)
    (htot : totalWeightENNReal w₀ ≠ ⊤) {S : Finset V} (hx : x ∈ S) (hy : y ∉ S) :
    (finsetWeight (shareOn {x, y} w₀) S : ℝ) ≤
      (totalWeightENNReal w₀).toReal * (1 - distProd G r S) := by
  classical
  have hfeas := (isFeasible_iff_of_totalWeightENNReal_ne_top htot).mp hw₀
  let M : ℝ := (totalWeightENNReal w₀).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hS_eq := finsetWeight_shareOn_pair_of_mem_of_notMem hadj.ne w₀ hx hy
  have hb1 : (finsetWeight w₀ (S.erase x) : ℝ) ≤ M * (1 - distProd G r (S.erase x)) :=
    hfeas (S.erase x)
  have hb2 : (finsetWeight w₀ (insert y S) : ℝ) ≤ M * (1 - distProd G r (insert y S)) :=
    hfeas (insert y S)
  have hpS : distProd G r S = distRatio G r x * distProd G r (S.erase x) := by
    conv_lhs => rw [← Finset.insert_erase hx]
    exact distProd_insert G r (Finset.notMem_erase x S)
  have hpins : distProd G r (insert y S) =
      distRatio G r y * (distRatio G r x * distProd G r (S.erase x)) := by
    rw [distProd_insert G r hy, hpS]
  have hineq : 2 * distRatio G r x ≤ 1 + distRatio G r x * distRatio G r y := by
    rw [Connected.distRatio_eq hG r x, Connected.distRatio_eq hG r y]
    exact edge_ratio_ineq (abs_dist_sub_le_one_of_adj r hadj)
  have hp_nonneg : 0 ≤ distProd G r (S.erase x) := distProd_nonneg G r (S.erase x)
  have hprod_ineq : 2 * distProd G r S ≤
      distProd G r (S.erase x) + distProd G r (insert y S) := by
    rw [hpS, hpins]
    nlinarith
  calc (finsetWeight (shareOn {x, y} w₀) S : ℝ)
      = ((finsetWeight w₀ (S.erase x) : ℝ) + (finsetWeight w₀ (insert y S) : ℝ)) / 2 := hS_eq
    _ ≤ (M * (1 - distProd G r (S.erase x)) +
          M * (1 - distProd G r (insert y S))) / 2 := by linarith
    _ = M * (1 - (distProd G r (S.erase x) + distProd G r (insert y S)) / 2) := by ring
    _ ≤ M * (1 - distProd G r S) := by nlinarith

/-- On a connected graph `G`, a single edge-sharing step preserves $r$-feasibility. -/
theorem IsFeasible.of_isEdgeSharingStep {G : SimpleGraph V} (hG : Connected G) {r : V}
    {w₀ w : V → ℝ≥0} (hw₀ : IsFeasible G r w₀) (hstep : IsEdgeSharingStep G w₀ w) :
    IsFeasible G r w := by
  classical
  rw [isEdgeSharingStep_def] at hstep
  rcases hstep with ⟨x, y, hadj, rfl⟩
  by_cases htot : totalWeightENNReal w₀ = ⊤
  · intro S
    rw [totalWeightENNReal_shareOn, htot]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hpos : 0 < ENNReal.ofReal (1 - distProd G r S) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr (Connected.distProd_lt_one_of_nonempty hG r hne))
      rw [ENNReal.top_mul hpos.ne']
      exact le_top
  · have htot' : totalWeightENNReal (shareOn {x, y} w₀) ≠ ⊤ := by
      rwa [totalWeightENNReal_shareOn]
    rw [isFeasible_iff_of_totalWeightENNReal_ne_top htot']
    intro S
    rw [totalWeightENNReal_shareOn]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · have hsub : (({x, y} : Finset V) : Set V) ⊆ (S : Set V) := by
          intro z hz
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
        have heq : finsetWeight (shareOn {x, y} w₀) S = finsetWeight w₀ S := by
          simpa using finsetWeight_shareOn_subset hsub w₀
        rw [heq]
        exact (isFeasible_iff_of_totalWeightENNReal_ne_top htot).mp hw₀ S
      · exact isFeasible_shareOn_pair_of_mem_of_notMem hG hadj hw₀ htot hx hy
    · by_cases hy : y ∈ S
      · rw [shareOn_pair_comm]
        exact isFeasible_shareOn_pair_of_mem_of_notMem hG hadj.symm hw₀ htot hy hx
      · have hdisj : Disjoint ({x, y} : Finset V) S := by simp [hx, hy]
        have heq : finsetWeight (shareOn {x, y} w₀) S = finsetWeight w₀ S := by
          simpa using finsetWeight_shareOn_disjoint hdisj w₀
        rw [heq]
        exact (isFeasible_iff_of_totalWeightENNReal_ne_top htot).mp hw₀ S

/-- On a connected graph `G` (finite or infinite), if `w₀` is $r$-feasible, then every weight
distribution `w` edge-reachable from `w₀` is also $r$-feasible. -/
theorem IsFeasible.of_isEdgeShareReachable {G : SimpleGraph V} (hG : Connected G) {r : V}
    {w₀ w : V → ℝ≥0} (hw₀ : IsFeasible G r w₀) (hreach : IsEdgeShareReachable G w₀ w) :
    IsFeasible G r w := by
  rw [isEdgeShareReachable_def] at hreach
  induction hreach with
  | refl => exact hw₀
  | tail _ hstep ih => exact ih.of_isEdgeSharingStep hG hstep

/-- On a connected graph `G` (finite or infinite), if `w` is edge-reachable from the unit weight
distribution $\mathds{1}_{\{r\}}$, then $w(v) \le \frac{1}{d_G(r, v) + 1}$ for every vertex `v`. -/
theorem weight_le_one_div_dist_add_one_of_isEdgeShareReachable {G : SimpleGraph V}
    (hG : Connected G) (r v : V) {w : V → ℝ≥0}
    (hw : IsEdgeShareReachable G (unitWeight r) w) :
    (w v : ℝ) ≤ 1 / ((G.dist r v : ℝ) + 1) := by
  have hfeas : IsFeasible G r w := (isFeasible_unitWeight G r).of_isEdgeShareReachable hG hw
  have htot : totalWeightENNReal w = 1 := by
    rw [hw.totalWeightENNReal_eq, totalWeightENNReal_unitWeight]
  have htot_ne : totalWeightENNReal w ≠ ⊤ := by simp [htot]
  have hbound := hfeas.apply_le_div_dist_add_one hG htot_ne v
  simpa [htot] using hbound

end EdgeReachability

/-! ### 3. Integer Intervals and the Product Inequality -/

section IntegerIntervals

/-- A subset `I : Set ℤ` is an integer interval if `I = Set.Icc a b` for some integers `a, b : ℤ`
(including the empty interval when `b < a`). -/
def IsIntInterval (I : Set ℤ) : Prop :=
  ∃ a b : ℤ, I = Set.Icc a b

lemma isIntInterval_def (I : Set ℤ) : IsIntInterval I ↔ ∃ a b : ℤ, I = Set.Icc a b := Iff.rfl

@[grind =]
lemma isIntInterval_iff {I : Set ℤ} : IsIntInterval I ↔ ∃ a b : ℤ, I = Set.Icc a b := Iff.rfl

@[simp]
lemma isIntInterval_Icc (a b : ℤ) : IsIntInterval (Set.Icc a b) := ⟨a, b, rfl⟩

@[simp]
lemma isIntInterval_empty : IsIntInterval (∅ : Set ℤ) :=
  ⟨1, 0, (Set.Icc_eq_empty (by omega)).symm⟩

@[simp]
lemma isIntInterval_singleton (a : ℤ) : IsIntInterval ({a} : Set ℤ) :=
  ⟨a, a, Set.Icc_self a |>.symm⟩

/-- A subset `I : Set ℕ` is a natural-number interval if `I = Set.Icc a b` for some `a, b : ℕ`. -/
def IsNatInterval (I : Set ℕ) : Prop :=
  ∃ a b : ℕ, I = Set.Icc a b

lemma isNatInterval_def (I : Set ℕ) : IsNatInterval I ↔ ∃ a b : ℕ, I = Set.Icc a b := Iff.rfl

@[grind =]
lemma isNatInterval_iff {I : Set ℕ} : IsNatInterval I ↔ ∃ a b : ℕ, I = Set.Icc a b := Iff.rfl

@[simp]
lemma isNatInterval_Icc (a b : ℕ) : IsNatInterval (Set.Icc a b) := ⟨a, b, rfl⟩

/-- Any subset `I : Set ℕ` (empty or nonempty) is a natural-number interval if and only if its cast
image `(Nat.cast : ℕ → ℤ) '' I` is an integer interval. -/
theorem isNatInterval_iff_isIntInterval_image (I : Set ℕ) :
    IsNatInterval I ↔ IsIntInterval ((Nat.cast : ℕ → ℤ) '' I) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a : ℤ), (b : ℤ), ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨n, ⟨hna, hnb⟩, rfl⟩
      exact ⟨by exact_mod_cast hna, by exact_mod_cast hnb⟩
    · rintro ⟨hza, hzb⟩
      have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg a) hza
      refine ⟨z.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hz0⟩
      · omega
      · omega
  · rintro ⟨a, b, hI⟩
    rcases I.eq_empty_or_nonempty with rfl | ⟨n₀, hn₀⟩
    · exact ⟨1, 0, (Set.Icc_eq_empty (by omega)).symm⟩
    · have hn₀_mem : (n₀ : ℤ) ∈ Set.Icc a b := hI ▸ ⟨n₀, hn₀, rfl⟩
      have hb0 : 0 ≤ b := le_trans (Nat.cast_nonneg n₀) hn₀_mem.2
      refine ⟨a.toNat, b.toNat, ?_⟩
      ext n
      have hiff : n ∈ I ↔ (n : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' I :=
        ⟨fun hn ↦ ⟨n, hn, rfl⟩, fun ⟨m, hm, hmn⟩ ↦ Nat.cast_injective hmn ▸ hm⟩
      rw [hiff, hI, Set.mem_Icc, Set.mem_Icc]
      omega

private lemma mem_range_walk_of_le {W : Type*} {H : SimpleGraph W} (f : W → ℤ)
    (hedg : ∀ u v : W, H.Adj u v → |f u - f v| ≤ 1) {u v : W} (p : H.Walk u v)
    {z : ℤ} (huz : f u ≤ z) (hzv : z ≤ f v) : ∃ w : W, f w = z := by
  induction p with
  | @nil a => exact ⟨a, le_antisymm huz hzv⟩
  | @cons a b c hadj rest ih =>
    by_cases hbz : f b < z
    · exact ih (by omega) hzv
    · push Not at hbz
      have hab := abs_le.mp (hedg a b hadj)
      by_cases haz : f a = z
      · exact ⟨a, haz⟩
      · have hfb : f b = z := by omega
        exact ⟨b, hfb⟩

/-- On any graph `G`, if `T` is a sharing set of `G`, then `{ (G.dist r v : ℤ) | v ∈ T }` is an
integer interval. -/
theorem isIntInterval_image_dist_of_isSharingSet {V : Type*} {G : SimpleGraph V}
    (r : V) {T : Set V} (hT : IsSharingSet G T) :
    IsIntInterval ((fun v : V ↦ (G.dist r v : ℤ)) '' T) := by
  classical
  let F : Finset V := hT.finite.toFinset
  have hF_coe : (F : Set V) = T := hT.finite.coe_toFinset
  let img : Finset ℤ := F.image (fun v ↦ (G.dist r v : ℤ))
  have himg_coe : (img : Set ℤ) = (fun v : V ↦ (G.dist r v : ℤ)) '' T := by
    rw [Finset.coe_image, hF_coe]
  have himg_ne : img.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hT.nonempty
    exact ⟨(G.dist r v₀ : ℤ), Finset.mem_image.mpr ⟨v₀, hT.finite.mem_toFinset.mpr hv₀, rfl⟩⟩
  refine ⟨img.min' himg_ne, img.max' himg_ne, ?_⟩
  rw [← himg_coe]
  ext z
  simp only [Finset.mem_coe, Set.mem_Icc]
  constructor
  · intro hz
    exact ⟨img.min'_le z hz, img.le_max' z hz⟩
  · rintro ⟨haz, hzb⟩
    obtain ⟨u, huF, hua⟩ := Finset.mem_image.mp (img.min'_mem himg_ne)
    obtain ⟨v, hvF, hvb⟩ := Finset.mem_image.mp (img.max'_mem himg_ne)
    let u' : T := ⟨u, hT.finite.mem_toFinset.mp huF⟩
    let v' : T := ⟨v, hT.finite.mem_toFinset.mp hvF⟩
    obtain ⟨p⟩ := hT.connected u' v'
    have hedg : ∀ x y : T, (G.induce T).Adj x y →
        |(G.dist r x.1 : ℤ) - (G.dist r y.1 : ℤ)| ≤ 1 := by
      intro x y hxy
      rw [abs_le]
      rcases (induce_adj.mp hxy).diff_dist_adj (u := r) with h | h | h <;> omega
    have huz : (G.dist r u'.1 : ℤ) ≤ z := by dsimp [u']; linarith
    have hzv : z ≤ (G.dist r v'.1 : ℤ) := by dsimp [v']; linarith
    obtain ⟨w, hw⟩ := mem_range_walk_of_le (fun x : T ↦ (G.dist r x.1 : ℤ)) hedg p huz hzv
    exact Finset.mem_image.mpr ⟨w.1, hT.finite.mem_toFinset.mpr w.2, hw⟩

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans hfga
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hiht : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hiht hft hga

private lemma prod_step_le_of_monotone_interval {n : ℕ} (hn : 0 < n) (z : Fin n → ℕ)
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < n, z ⟨m + 1, hm⟩ ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1) :
    ∀ k : Fin n, z k ≤ z ⟨0, hn⟩ + k.1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_lt hk
    have h1 : z ⟨m, hm⟩ ≤ z ⟨0, hn⟩ + m := ih hm
    have h2 : z ⟨m + 1, hk⟩ ≤ z ⟨m, hm⟩ + 1 := hstep m hk
    change z ⟨m + 1, hk⟩ ≤ z ⟨0, hn⟩ + (m + 1)
    omega

private lemma prod_ge_step_of_monotone_interval {n : ℕ} (hn : 0 < n) (z : Fin n → ℕ)
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < n, z ⟨m + 1, hm⟩ ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1) :
    ∀ k : Fin n, z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ z k + (n - 1 - k.1) := by
  intro ⟨k, hk⟩
  have haux : ∀ d : ℕ, ∀ m : ℕ, (hm : m + d < n) →
      z ⟨m + d, hm⟩ ≤ z ⟨m, by omega⟩ + d := by
    intro d
    induction d with
    | zero => intro m hm; simp
    | succ d ih =>
      intro m hm
      have hmd : m + d < n := by omega
      have h1 := ih m hmd
      have h2 := hstep (m + d) hm
      have heq : (⟨m + (d + 1), hm⟩ : Fin n) = ⟨(m + d) + 1, hm⟩ :=
        Fin.ext (Nat.add_assoc m d 1).symm
      rw [heq]
      omega
  have hsub : k + (n - 1 - k) = n - 1 := by omega
  have hk' : k + (n - 1 - k) < n := by omega
  have hres := haux (n - 1 - k) k hk'
  have heq : (⟨k + (n - 1 - k), hk'⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    Fin.ext hsub
  rw [heq] at hres
  exact hres

private lemma prod_div_upper_telescope : ∀ (s a : ℕ), 0 < a →
    (∏ i : Fin s, (((a + i.1 : ℕ) : ℝ) + 1) / ((a + i.1 : ℕ) : ℝ)) = ((a + s : ℝ) / (a : ℝ)) := by
  intro s
  induction s with
  | zero => intro a ha; simp [ne_of_gt (Nat.cast_pos.mpr ha)]
  | succ s ih =>
    intro a ha
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih a ha]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have has_pos : (0 : ℝ) < (a : ℝ) + (s : ℝ) := by positivity
    push_cast
    field_simp
    ring

private lemma prod_div_lower_telescope : ∀ (t a : ℕ), t < a →
    (∏ j : Fin t, (((a - 1 - j.1 : ℕ) : ℝ) / (((a - 1 - j.1 : ℕ) : ℝ) + 1))) =
      (((a : ℝ) - (t : ℝ)) / (a : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    simp [ha_pos.ne']
  | succ t ih =>
    intro a ha
    have ht : t < a := by omega
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih a ht]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hat1 : ((a - 1 - t : ℕ) : ℝ) = (a : ℝ) - 1 - (t : ℝ) := by
      have hle : a - 1 - t + 1 + t = a := by omega
      have hcast : (((a - 1 - t + 1 + t : ℕ) : ℝ)) = (a : ℝ) := by exact_mod_cast hle
      push_cast at hcast
      linarith
    rw [hat1]
    have hden : (a : ℝ) - 1 - (t : ℝ) + 1 = (a : ℝ) - (t : ℝ) := by ring
    have hden_pos : (0 : ℝ) < (a : ℝ) - (t : ℝ) := by
      have hlt : (t : ℝ) < (a : ℝ) := by exact_mod_cast ht
      linarith
    rw [hden]
    push_cast
    field_simp
    ring

private lemma sorted_step_of_isIntInterval {n : ℕ} (z : Fin n → ℕ) (hmono : Monotone z)
    (hint : IsIntInterval ((fun k : Fin n ↦ (z k : ℤ)) '' Set.univ))
    (m : ℕ) (hm : m + 1 < n) :
    z ⟨m + 1, hm⟩ ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 := by
  by_contra! hgt
  rcases hint with ⟨a, b, hI⟩
  have hmem_k : (z ⟨m, Nat.lt_of_succ_lt hm⟩ : ℤ) ∈ Set.Icc a b :=
    hI ▸ ⟨⟨m, Nat.lt_of_succ_lt hm⟩, Set.mem_univ _, rfl⟩
  have hmem_k1 : (z ⟨m + 1, hm⟩ : ℤ) ∈ Set.Icc a b :=
    hI ▸ ⟨⟨m + 1, hm⟩, Set.mem_univ _, rfl⟩
  have hmid : (z ⟨m, Nat.lt_of_succ_lt hm⟩ : ℤ) + 1 ∈ Set.Icc a b := by
    simp only [Set.mem_Icc] at hmem_k hmem_k1 ⊢
    omega
  rw [← hI] at hmid
  rcases hmid with ⟨idx, _, hidx⟩
  dsimp only at hidx
  have hmz : z idx = z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 := by omega
  by_cases hmk : idx.1 ≤ m
  · have hle : z idx ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ := hmono (Fin.le_iff_val_le_val.mpr hmk)
    omega
  · have hm1 : m + 1 ≤ idx.1 := by omega
    have hkm1 : (⟨m + 1, hm⟩ : Fin n) ≤ idx := Fin.le_iff_val_le_val.mpr hm1
    have hle : z ⟨m + 1, hm⟩ ≤ z idx := hmono hkm1
    omega

private lemma partial_prod_swap_le {s t : ℕ} (g : Fin (t + s) → ℕ) {p q : Fin (t + s)}
    (hpq : p < q) (hval : g q < g p) :
    (∏ i : Fin s, (g (Fin.natAdd t i) : ℝ)) *
        (∏ j : Fin t, ((g (Fin.castAdd s j) : ℝ) + 1)) ≤
      (∏ i : Fin s, ((g ∘ Equiv.swap p q) (Fin.natAdd t i) : ℝ)) *
        (∏ j : Fin t, (((g ∘ Equiv.swap p q) (Fin.castAdd s j) : ℝ) + 1)) := by
  classical
  let g' := g ∘ Equiv.swap p q
  by_cases hp : p.1 < t
  · by_cases hq : q.1 < t
    · let j_p : Fin t := ⟨p.1, hp⟩
      let j_q : Fin t := ⟨q.1, hq⟩
      have hjp : Fin.castAdd s j_p = p := Fin.ext rfl
      have hjq : Fin.castAdd s j_q = q := Fin.ext rfl
      have hx_eq : ∀ i : Fin s, g' (Fin.natAdd t i) = g (Fin.natAdd t i) := fun i ↦ by
        have hnep : Fin.natAdd t i ≠ p := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        have hneq : Fin.natAdd t i ≠ q := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [g', Equiv.swap_apply_of_ne_of_ne hnep hneq]
      have hy_perm :
          ∀ j : Fin t, g' (Fin.castAdd s j) = g (Fin.castAdd s (Equiv.swap j_p j_q j)) := by
        intro j
        by_cases h1 : j = j_p
        · subst h1; simp [g', hjp, hjq]
        · by_cases h2 : j = j_q
          · subst h2; simp [g', hjp, hjq]
          · have hn1 : Fin.castAdd s j ≠ p := fun h ↦ h1 <| Fin.ext <| by
              simpa [j_p] using congr_arg Fin.val h
            have hn2 : Fin.castAdd s j ≠ q := fun h ↦ h2 <| Fin.ext <| by
              simpa [j_q] using congr_arg Fin.val h
            simp [g', Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
      have hpx :
          (∏ i : Fin s, (g' (Fin.natAdd t i) : ℝ)) = ∏ i : Fin s, (g (Fin.natAdd t i) : ℝ) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hx_eq i]
      have hpy : (∏ j : Fin t, ((g' (Fin.castAdd s j) : ℝ) + 1)) =
          ∏ j : Fin t, ((g (Fin.castAdd s j) : ℝ) + 1) := by
        simp_rw [hy_perm]
        exact Equiv.prod_comp (Equiv.swap j_p j_q) fun j ↦ ((g (Fin.castAdd s j) : ℝ) + 1)
      rw [hpx, hpy]
    · let j₀ : Fin t := ⟨p.1, hp⟩
      let i₀ : Fin s := ⟨q.1 - t, by omega⟩
      have hj0 : Fin.castAdd s j₀ = p := Fin.ext rfl
      have hi0 : Fin.natAdd t i₀ = q := Fin.ext (by dsimp [i₀]; omega)
      have hx_split : (∏ i : Fin s, (g (Fin.natAdd t i) : ℝ)) =
          (g q : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (g (Fin.natAdd t i) : ℝ))
          (Finset.mem_univ i₀), hi0]
      have hx'_split : (∏ i : Fin s, (g' (Fin.natAdd t i) : ℝ)) =
          (g p : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (g' (Fin.natAdd t i) : ℝ))
          (Finset.mem_univ i₀)]
        have hhead : g' (Fin.natAdd t i₀) = g p := by simp [g', hi0]
        rw [hhead]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne_i0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hnep : Fin.natAdd t i ≠ p := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        have hneq : Fin.natAdd t i ≠ q := fun h ↦ hne_i0 <| Fin.ext <| by
          have := congr_arg Fin.val h; dsimp [i₀] at this ⊢; omega
        simp [g', Equiv.swap_apply_of_ne_of_ne hnep hneq]
      have hy_split : (∏ j : Fin t, ((g (Fin.castAdd s j) : ℝ) + 1)) =
          ((g p : ℝ) + 1) * ∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((g (Fin.castAdd s j) : ℝ) + 1))
          (Finset.mem_univ j₀), hj0]
      have hy'_split : (∏ j : Fin t, ((g' (Fin.castAdd s j) : ℝ) + 1)) =
          ((g q : ℝ) + 1) * ∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((g' (Fin.castAdd s j) : ℝ) + 1))
          (Finset.mem_univ j₀)]
        have hhead : g' (Fin.castAdd s j₀) = g q := by simp [g', hj0]
        rw [hhead]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne_j0 : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hnep : Fin.castAdd s j ≠ p := fun h ↦ hne_j0 <| Fin.ext <| by
          simpa [j₀] using congr_arg Fin.val h
        have hneq : Fin.castAdd s j ≠ q := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [g', Equiv.swap_apply_of_ne_of_ne hnep hneq]
      rw [hx_split, hx'_split, hy_split, hy'_split]
      have hrest_x : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hrest_y : 0 ≤ ∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      have hrest : 0 ≤ (∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ)) *
          (∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1)) :=
        mul_nonneg hrest_x hrest_y
      have hle_r : (g q : ℝ) ≤ (g p : ℝ) := by exact_mod_cast hval.le
      have hpair : (g q : ℝ) * ((g p : ℝ) + 1) ≤ (g p : ℝ) * ((g q : ℝ) + 1) := by linarith
      calc ((g q : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ)) *
            (((g p : ℝ) + 1) * ∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1))
          = ((g q : ℝ) * ((g p : ℝ) + 1)) *
              ((∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ)) *
                (∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1))) := by ring
        _ ≤ ((g p : ℝ) * ((g q : ℝ) + 1)) *
              ((∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ)) *
                (∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hpair hrest
        _ = ((g p : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g (Fin.natAdd t i) : ℝ)) *
              (((g q : ℝ) + 1) * ∏ j ∈ Finset.univ.erase j₀, ((g (Fin.castAdd s j) : ℝ) + 1)) := by
            ring
  · have hq_ge : t ≤ q.1 := by have := Fin.lt_def.mp hpq; omega
    let i_p : Fin s := ⟨p.1 - t, by omega⟩
    let i_q : Fin s := ⟨q.1 - t, by omega⟩
    have hip : Fin.natAdd t i_p = p := Fin.ext (by dsimp [i_p]; omega)
    have hiq : Fin.natAdd t i_q = q := Fin.ext (by dsimp [i_q]; omega)
    have hy_eq : ∀ j : Fin t, g' (Fin.castAdd s j) = g (Fin.castAdd s j) := fun j ↦ by
      have hnep : Fin.castAdd s j ≠ p := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      have hneq : Fin.castAdd s j ≠ q := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      simp [g', Equiv.swap_apply_of_ne_of_ne hnep hneq]
    have hx_perm : ∀ i : Fin s, g' (Fin.natAdd t i) = g (Fin.natAdd t (Equiv.swap i_p i_q i)) := by
      intro i
      by_cases h1 : i = i_p
      · subst h1; simp [g', hip, hiq]
      · by_cases h2 : i = i_q
        · subst h2; simp [g', hip, hiq]
        · have hn1 : Fin.natAdd t i ≠ p := fun h ↦ h1 <| Fin.ext <| by
            have := congr_arg Fin.val h; dsimp [i_p] at this ⊢; omega
          have hn2 : Fin.natAdd t i ≠ q := fun h ↦ h2 <| Fin.ext <| by
            have := congr_arg Fin.val h; dsimp [i_q] at this ⊢; omega
          simp [g', Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
    have hpy : (∏ j : Fin t, ((g' (Fin.castAdd s j) : ℝ) + 1)) =
        ∏ j : Fin t, ((g (Fin.castAdd s j) : ℝ) + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hy_eq j]
    have hpx : (∏ i : Fin s, (g' (Fin.natAdd t i) : ℝ)) =
        ∏ i : Fin s, (g (Fin.natAdd t i) : ℝ) := by
      simp_rw [hx_perm]
      exact Equiv.prod_comp (Equiv.swap i_p i_q) fun i ↦ (g (Fin.natAdd t i) : ℝ)
    rw [hpx, hpy]

private lemma sorted_upper_ratio_ge {s t : ℕ} (hs : 0 < s) (z : Fin (t + s) → ℕ)
    (hmono : Monotone z)
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < t + s, z ⟨m + 1, hm⟩ ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1)
    (ha_pos : 0 < z (Fin.natAdd t ⟨0, hs⟩)) :
    let x : Fin s → ℕ := fun i ↦ z (Fin.natAdd t i)
    let a : ℕ := x ⟨0, hs⟩
    (((a + s : ℝ) / (a : ℝ)) ≤ ∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) ∧
      ((∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) * (∏ i, (x i : ℝ)) =
        ∏ i, ((x i : ℝ) + 1)) := by
  intro x a
  have ha_pos' : 0 < a := ha_pos
  have hx_pos : ∀ i : Fin s, 0 < x i := fun i ↦ by
    have hle : a ≤ x i :=
      hmono <| Fin.le_iff_val_le_val.mpr (by dsimp [Fin.natAdd]; omega)
    omega
  have hx_upper : ∀ i : Fin s, x i ≤ a + i.1 := by
    have x_step : ∀ m : ℕ, ∀ hm : m + 1 < s,
        x ⟨m + 1, hm⟩ ≤ x ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 := by
      intro m hm
      have h := hstep (t + m) (by omega)
      have heq1 : (⟨(t + m) + 1, by omega⟩ : Fin (t + s)) = Fin.natAdd t ⟨m + 1, hm⟩ :=
        Fin.ext (Nat.add_assoc t m 1)
      have heq2 : (⟨t + m, by omega⟩ : Fin (t + s)) =
          Fin.natAdd t ⟨m, Nat.lt_of_succ_lt hm⟩ := Fin.ext rfl
      rw [heq1, heq2] at h
      exact h
    exact prod_step_le_of_monotone_interval hs x x_step
  refine ⟨?_, ?_⟩
  · rw [← prod_div_upper_telescope s a ha_pos']
    refine finset_prod_le_prod_nonneg Finset.univ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    have hxi_pos : (0 : ℝ) < (x i : ℝ) := Nat.cast_pos.mpr (hx_pos i)
    have hai_pos : (0 : ℝ) < ((a + i.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hxi_le : (x i : ℝ) ≤ ((a + i.1 : ℕ) : ℝ) := by exact_mod_cast hx_upper i
    rw [div_le_div_iff₀ hai_pos hxi_pos]
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (hx_pos i)).ne'

private lemma sorted_lower_ratio_ge {s t : ℕ} (hs : 0 < s) (z : Fin (t + s) → ℕ)
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < t + s, z ⟨m + 1, hm⟩ ≤ z ⟨m, Nat.lt_of_succ_lt hm⟩ + 1)
    (hat : t < z (Fin.natAdd t ⟨0, hs⟩)) :
    let y : Fin t → ℕ := fun j ↦ z (Fin.castAdd s j)
    let a : ℕ := z (Fin.natAdd t ⟨0, hs⟩)
    ((((a : ℝ) - (t : ℝ)) / (a : ℝ)) ≤ ∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) ∧
      ((∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) * (∏ j, ((y j : ℝ) + 1)) =
        ∏ j, (y j : ℝ)) := by
  intro y a
  have hy_lower : ∀ j : Fin t, a - 1 - (t - 1 - j.1) ≤ y j := by
    let z_init : Fin (t + 1) → ℕ := fun k ↦ z ⟨k.1, by omega⟩
    have hz_step : ∀ m : ℕ, ∀ hm : m + 1 < t + 1,
        z_init ⟨m + 1, hm⟩ ≤ z_init ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 :=
      fun m hm ↦ hstep m (by omega)
    intro j
    have h1 := prod_ge_step_of_monotone_interval (Nat.succ_pos t) z_init hz_step ⟨j.1, by omega⟩
    have hlast : z_init ⟨t + 1 - 1, Nat.sub_lt (Nat.succ_pos t) zero_lt_one⟩ = a :=
      congr_arg z (Fin.ext (by simp [Fin.natAdd]))
    have hj_eq : z_init ⟨j.1, by omega⟩ = y j := rfl
    have hsub_idx : t + 1 - 1 - j.1 = t - 1 - j.1 + 1 := by omega
    dsimp only at h1
    rw [hlast, hj_eq, hsub_idx] at h1
    omega
  let y_rev : Fin t → ℕ := fun j ↦ y (Fin.rev j)
  have hy_rev_prod : (∏ j : Fin t, ((y_rev j : ℝ) / ((y_rev j : ℝ) + 1))) =
      ∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1)) :=
    Equiv.prod_comp Fin.revPerm fun j ↦ (y j : ℝ) / ((y j : ℝ) + 1)
  refine ⟨?_, ?_⟩
  · rw [← hy_rev_prod, ← prod_div_lower_telescope t a hat]
    refine finset_prod_le_prod_nonneg Finset.univ (fun j _ ↦ by positivity) fun j _ ↦ ?_
    have hj_le : a - 1 - j.1 ≤ y_rev j := by
      have h := hy_lower (Fin.rev j)
      have hsub : t - 1 - (Fin.rev j).1 = j.1 := by rw [Fin.val_rev]; omega
      rwa [hsub] at h
    have hj_le_r : ((a - 1 - j.1 : ℕ) : ℝ) ≤ (y_rev j : ℝ) := by exact_mod_cast hj_le
    have hden1 : (0 : ℝ) < ((a - 1 - j.1 : ℕ) : ℝ) + 1 := by positivity
    have hden2 : (0 : ℝ) < (y_rev j : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    linarith
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ div_mul_cancel₀ _ (by positivity)

private lemma sorted_int_interval_prod_ineq {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (z : Fin (t + s) → ℕ) (hmono : Monotone z)
    (hint : IsIntInterval ((fun k : Fin (t + s) ↦ (z k : ℤ)) '' Set.univ)) :
    let y : Fin t → ℕ := fun j ↦ z (Fin.castAdd s j)
    let x : Fin s → ℕ := fun i ↦ z (Fin.natAdd t i)
    (∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)) ≤
      (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
        (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
  intro y x
  have hstep := sorted_step_of_isIntInterval z hmono hint
  by_cases hx0 : x ⟨0, hs⟩ = 0
  · have hpx : (∏ i, (x i : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hs⟩) (by simp [hx0])
    rw [hpx, zero_mul]
    have hs_nonneg :
        0 ≤ (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) := by
      rw [hpx, mul_zero, zero_mul]
    have ht_nonneg : 0 ≤
        (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
      have h1 : 0 ≤ ∏ i, ((x i : ℝ) + 1) := Finset.prod_nonneg fun _ _ ↦ by positivity
      have h2 : 0 ≤ ∏ j, ((y j : ℝ) + 1) := Finset.prod_nonneg fun _ _ ↦ by positivity
      positivity
    linarith
  · have ha_pos : 0 < x ⟨0, hs⟩ := Nat.pos_of_ne_zero hx0
    let a : ℕ := x ⟨0, hs⟩
    have hx_pos : ∀ i : Fin s, 0 < x i := fun i ↦ by
      have hle : x ⟨0, hs⟩ ≤ x i :=
        hmono <| Fin.le_iff_val_le_val.mpr (by dsimp [Fin.natAdd]; omega)
      omega
    have hprod_pos : 0 < (∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)) :=
      mul_pos (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hx_pos i))
        (Finset.prod_pos fun _ _ ↦ by positivity)
    obtain ⟨hx_ratio_ge, hprod_x_eq⟩ := sorted_upper_ratio_ge hs z hmono hstep ha_pos
    have hst_pos : (0 : ℝ) < (s : ℝ) + (t : ℝ) := by positivity
    by_cases hat : a ≤ t
    · have ht_term : 1 ≤ (t : ℝ) / ((s : ℝ) + (t : ℝ)) * ((a + s : ℝ) / (a : ℝ)) := by
        have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
        have hat_r : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast hat
        rw [div_mul_div_comm, one_le_div (mul_pos hst_pos ha_r)]
        have hs_r : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith
      have ht_prod : 1 ≤
          (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) :=
        ht_term.trans (mul_le_mul_of_nonneg_left hx_ratio_ge (by positivity))
      have hmul := mul_le_mul_of_nonneg_right ht_prod hprod_pos.le
      have hrhs_eq : ((t : ℝ) / ((s : ℝ) + (t : ℝ)) *
          (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ)))) *
            ((∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1))) =
          (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
            (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
        calc ((t : ℝ) / ((s : ℝ) + (t : ℝ)) *
              (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ)))) *
                ((∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)))
            = (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                ((∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) * (∏ i, (x i : ℝ))) *
                (∏ j, ((y j : ℝ) + 1)) := by ring
          _ = (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by rw [hprod_x_eq]
      have hs_nonneg :
          0 ≤ (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) := by
        have hy_prod_nonneg : 0 ≤ ∏ j, (y j : ℝ) :=
          Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        positivity
      linarith
    · push Not at hat
      obtain ⟨hy_ratio_ge, hprod_y_eq⟩ := sorted_lower_ratio_ge hs z hstep hat
      have hcomb : 1 ≤
          (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) +
            (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) := by
        have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
        have heq1 : (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (((a : ℝ) - (t : ℝ)) / (a : ℝ)) +
            (t : ℝ) / ((s : ℝ) + (t : ℝ)) * ((a + s : ℝ) / (a : ℝ)) = 1 := by
          field_simp; ring
        have hterm1 := mul_le_mul_of_nonneg_left hy_ratio_ge
          (show (0 : ℝ) ≤ (s : ℝ) / ((s : ℝ) + (t : ℝ)) by positivity)
        have hterm2 := mul_le_mul_of_nonneg_left hx_ratio_ge
          (show (0 : ℝ) ≤ (t : ℝ) / ((s : ℝ) + (t : ℝ)) by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcomb hprod_pos.le
      have hrhs_eq :
          ((s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) +
            (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
              (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ)))) *
              ((∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1))) =
          (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
            (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
              (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
        calc ((s : ℝ) / ((s : ℝ) + (t : ℝ)) *
                (∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                (∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ)))) *
                ((∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)))
            = (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) *
                ((∏ j : Fin t, ((y j : ℝ) / ((y j : ℝ) + 1))) * (∏ j, ((y j : ℝ) + 1))) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                ((∏ i : Fin s, (((x i : ℝ) + 1) / (x i : ℝ))) * (∏ i, (x i : ℝ))) *
                (∏ j, ((y j : ℝ) + 1)) := by ring
          _ = (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
                rw [hprod_y_eq, hprod_x_eq]
      linarith

/-- Product inequality on integer intervals: if $s + t > 0$ and the combined values of
`x : Fin s → ℕ` and `y : Fin t → ℕ` form an integer interval, then
$$\prod_{i=1}^s x_i \prod_{j=1}^t (y_j + 1) \le
  \frac{s}{s + t} \prod_{i=1}^s x_i \prod_{j=1}^t y_j +
  \frac{t}{s + t} \prod_{i=1}^s (x_i + 1) \prod_{j=1}^t (y_j + 1).$$ -/
theorem int_interval_prod_ineq {s t : ℕ} (hst : 0 < s + t) (x : Fin s → ℕ) (y : Fin t → ℕ)
    (hint : IsIntInterval
      ((fun i ↦ (x i : ℤ)) '' Set.univ ∪ (fun j ↦ (y j : ℤ)) '' Set.univ)) :
    (∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)) ≤
      (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
        (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have ht : 0 < t := by omega
    have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    simp [ht_r]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hs_r : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
      simp [hs_r]
    · let u0 : Fin (t + s) → ℕ := Fin.append y x
      let σ : Equiv.Perm (Fin (t + s)) := Tuple.sort u0
      let z : Fin (t + s) → ℕ := u0 ∘ σ
      have hz_mono : Monotone z := Tuple.monotone_sort u0
      have hz_int : IsIntInterval ((fun k : Fin (t + s) ↦ (z k : ℤ)) '' Set.univ) := by
        have himg : ((fun k : Fin (t + s) ↦ (z k : ℤ)) '' Set.univ) =
            (fun i ↦ (x i : ℤ)) '' Set.univ ∪ (fun j ↦ (y j : ℤ)) '' Set.univ := by
          ext v
          simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_union]
          constructor
          · rintro ⟨k, rfl⟩
            by_cases hlt : (σ k).1 < t
            · right
              let j : Fin t := ⟨(σ k).1, hlt⟩
              have heq : σ k = Fin.castAdd s j := Fin.ext rfl
              refine ⟨j, ?_⟩
              have hval : z k = y j := by
                change u0 (σ k) = y j
                rw [heq]
                exact Fin.append_left y x j
              rw [hval]
            · left
              let i : Fin s := ⟨(σ k).1 - t, by omega⟩
              have heq : σ k = Fin.natAdd t i := Fin.ext (by dsimp [i]; omega)
              refine ⟨i, ?_⟩
              have hval : z k = x i := by
                change u0 (σ k) = x i
                rw [heq]
                exact Fin.append_right y x i
              rw [hval]
          · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
            · refine ⟨σ.symm (Fin.natAdd t i), ?_⟩
              have hval : z (σ.symm (Fin.natAdd t i)) = x i := by
                change u0 (σ (σ.symm (Fin.natAdd t i))) = x i
                rw [Equiv.apply_symm_apply]
                exact Fin.append_right y x i
              rw [hval]
            · refine ⟨σ.symm (Fin.castAdd s j), ?_⟩
              have hval : z (σ.symm (Fin.castAdd s j)) = y j := by
                change u0 (σ (σ.symm (Fin.castAdd s j))) = y j
                rw [Equiv.apply_symm_apply]
                exact Fin.append_left y x j
              rw [hval]
        rwa [himg]
      let y' : Fin t → ℕ := fun j ↦ z (Fin.castAdd s j)
      let x' : Fin s → ℕ := fun i ↦ z (Fin.natAdd t i)
      have hsorted := sorted_int_interval_prod_ineq hs ht z hz_mono hz_int
      have hbubble : (∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1)) ≤
          (∏ i, (x' i : ℝ)) * (∏ j, ((y' j : ℝ) + 1)) := by
        let P : (Fin (t + s) → ℕ) → Prop := fun g ↦
          (∏ i : Fin s, (u0 (Fin.natAdd t i) : ℝ)) *
              (∏ j : Fin t, ((u0 (Fin.castAdd s j) : ℝ) + 1)) ≤
            (∏ i : Fin s, (g (Fin.natAdd t i) : ℝ)) *
              (∏ j : Fin t, ((g (Fin.castAdd s j) : ℝ) + 1))
        have hP : P z := Tuple.bubble_sort_induction (f := u0) (P := P) le_rfl
          (fun g p q hpq hval hPg ↦ hPg.trans (partial_prod_swap_le g hpq hval))
        have hu0_x : ∀ i : Fin s, u0 (Fin.natAdd t i) = x i := Fin.append_right y x
        have hu0_y : ∀ j : Fin t, u0 (Fin.castAdd s j) = y j := Fin.append_left y x
        dsimp only [P] at hP
        simp_rw [hu0_x, hu0_y] at hP
        exact hP
      have hprod_all : ∀ f : ℕ → ℝ,
          (∏ i, f (x' i)) * (∏ j, f (y' j)) = (∏ i, f (x i)) * (∏ j, f (y j)) := by
        intro f
        have h1 : (∏ j, f (y' j)) * (∏ i, f (x' i)) = ∏ k : Fin (t + s), f (z k) :=
          (Fin.prod_univ_add fun k ↦ f (z k)).symm
        have h2 : (∏ k : Fin (t + s), f (z k)) = ∏ k : Fin (t + s), f (u0 k) :=
          Equiv.prod_comp σ fun k ↦ f (u0 k)
        have h3 : (∏ k : Fin (t + s), f (u0 k)) = (∏ j, f (y j)) * (∏ i, f (x i)) := by
          rw [Fin.prod_univ_add]
          have hl : (∏ j : Fin t, f (u0 (Fin.castAdd s j))) = ∏ j : Fin t, f (y j) :=
            Finset.prod_congr rfl fun j _ ↦ congr_arg f (Fin.append_left y x j)
          have hr : (∏ i : Fin s, f (u0 (Fin.natAdd t i))) = ∏ i : Fin s, f (x i) :=
            Finset.prod_congr rfl fun i _ ↦ congr_arg f (Fin.append_right y x i)
          rw [hl, hr]
        linarith
      have hp1 : (∏ i, (x' i : ℝ)) * (∏ j, (y' j : ℝ)) =
          (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) := hprod_all fun n ↦ (n : ℝ)
      have hp2 : (∏ i, ((x' i : ℝ) + 1)) * (∏ j, ((y' j : ℝ) + 1)) =
          (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) := hprod_all fun n ↦ (n : ℝ) + 1
      calc (∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1))
          ≤ (∏ i, (x' i : ℝ)) * (∏ j, ((y' j : ℝ) + 1)) := hbubble
        _ ≤ (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x' i : ℝ)) * (∏ j, (y' j : ℝ)) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x' i : ℝ) + 1)) *
                (∏ j, ((y' j : ℝ) + 1)) := hsorted
        _ = (s : ℝ) / ((s : ℝ) + (t : ℝ)) * ((∏ i, (x' i : ℝ)) * (∏ j, (y' j : ℝ))) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                ((∏ i, ((x' i : ℝ) + 1)) * (∏ j, ((y' j : ℝ) + 1))) := by ring
        _ = (s : ℝ) / ((s : ℝ) + (t : ℝ)) * ((∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ))) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) *
                ((∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1))) := by rw [hp1, hp2]
        _ = (s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
              (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x i : ℝ) + 1)) *
                (∏ j, ((y j : ℝ) + 1)) := by ring

end IntegerIntervals

/-! ### 4. General Sharing Moves, Main Corollary, and Tightness -/

section GeneralSharing

variable {V : Type*}

private lemma finsetWeight_shareOn_eq_comb [DecidableEq V] {F : Finset V} (hF : F.Nonempty)
    (w₀ : V → ℝ≥0) (S : Finset V) :
    (finsetWeight (shareOn (F : Set V) w₀) S : ℝ) =
      (((S ∩ F).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S ∪ F) : ℝ) +
        (((F \ S).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S \ F) : ℝ) := by
  let s := (S ∩ F).card
  let t := (F \ S).card
  have hcard_F : F.card = s + t := by
    have h := Finset.card_inter_add_card_sdiff F S
    rw [Finset.inter_comm] at h
    exact h.symm
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hsplit_share : (finsetWeight (shareOn (F : Set V) w₀) S : ℝ) =
      (finsetWeight (shareOn (F : Set V) w₀) (S \ F) : ℝ) +
        (finsetWeight (shareOn (F : Set V) w₀) (S ∩ F) : ℝ) := by
    exact_mod_cast (finsetWeight_sdiff_add_finsetWeight_inter _ S F).symm
  have hsdiff_eq : finsetWeight (shareOn (F : Set V) w₀) (S \ F) = finsetWeight w₀ (S \ F) :=
    finsetWeight_shareOn_disjoint Finset.disjoint_sdiff w₀
  have hinter_eq : (finsetWeight (shareOn (F : Set V) w₀) (S ∩ F) : ℝ) =
      ((s : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ F : ℝ) := by
    rw [coe_finsetWeight]
    have hconst : ∀ x ∈ S ∩ F,
        (shareOn (F : Set V) w₀ x : ℝ) = (finsetWeight w₀ F : ℝ) / (F.card : ℝ) := fun x hx ↦ by
      rw [shareOn_coe_finset_apply_of_mem w₀ (Finset.mem_inter.mp hx).2]
      push_cast; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    dsimp [s]
    ring
  have hunion_eq : (finsetWeight w₀ (S ∪ F) : ℝ) =
      (finsetWeight w₀ (S \ F) : ℝ) + (finsetWeight w₀ F : ℝ) := by
    have hdisj : Disjoint (S \ F) F := Finset.sdiff_disjoint
    have hu : (S \ F) ∪ F = S ∪ F := Finset.sdiff_union_self_eq_union
    rw [← hu]
    exact_mod_cast finsetWeight_union_disjoint hdisj
  rw [hsplit_share, hsdiff_eq, hinter_eq, hunion_eq]
  have hcard_r : (F.card : ℝ) = (s : ℝ) + (t : ℝ) := by exact_mod_cast hcard_F
  dsimp [s, t] at hcard_r ⊢
  field_simp
  rw [hcard_r]
  ring

private lemma distProd_comb_ge_of_isSharingSet [DecidableEq V] {G : SimpleGraph V}
    (hG : Connected G) (r : V) {T : Set V} (hT : IsSharingSet G T) (S : Finset V) :
    let F : Finset V := hT.finite.toFinset
    distProd G r S ≤
      (((S ∩ F).card : ℝ) / (F.card : ℝ)) * distProd G r (S ∪ F) +
        (((F \ S).card : ℝ) / (F.card : ℝ)) * distProd G r (S \ F) := by
  intro F
  have hF_ne : F.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hT.nonempty
    exact ⟨v₀, hT.finite.mem_toFinset.mpr hv₀⟩
  let A : Finset V := S ∩ F
  let B : Finset V := F \ S
  let s := A.card
  let t := B.card
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp hzB).2 (Finset.mem_inter.mp hzA).1
  have hAB_union : A ∪ B = F := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcard_F : F.card = s + t := by
    rw [← hAB_union]
    exact Finset.card_union_of_disjoint hAB_disj
  have hst : 0 < s + t := by
    rw [← hcard_F]
    exact Finset.card_pos.mpr hF_ne
  by_cases hrS : r ∈ S
  · rw [distProd_eq_zero_of_mem hrS]
    have h1 : 0 ≤ distProd G r (S ∪ F) := distProd_nonneg G r (S ∪ F)
    have h2 : 0 ≤ distProd G r (S \ F) := distProd_nonneg G r (S \ F)
    have hc1 : 0 ≤ ((S ∩ F).card : ℝ) / (F.card : ℝ) := by positivity
    have hc2 : 0 ≤ ((F \ S).card : ℝ) / (F.card : ℝ) := by positivity
    exact add_nonneg (mul_nonneg hc1 h1) (mul_nonneg hc2 h2)
  · let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let x : Fin s → ℕ := fun i ↦ G.dist r (eA i).1
    let y : Fin t → ℕ := fun j ↦ G.dist r (eB j).1
    have hint : IsIntInterval
        ((fun i ↦ (x i : ℤ)) '' Set.univ ∪ (fun j ↦ (y j : ℤ)) '' Set.univ) := by
      have himg : ((fun i ↦ (x i : ℤ)) '' Set.univ ∪ (fun j ↦ (y j : ℤ)) '' Set.univ) =
          (fun v : V ↦ (G.dist r v : ℤ)) '' T := by
        ext v
        simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨(eA i).1, hT.finite.mem_toFinset.mp (Finset.mem_inter.mp (eA i).2).2, rfl⟩
          · exact ⟨(eB j).1, hT.finite.mem_toFinset.mp (Finset.mem_sdiff.mp (eB j).2).1, rfl⟩
        · rintro ⟨w, hwT, rfl⟩
          have hwF : w ∈ F := hT.finite.mem_toFinset.mpr hwT
          rw [← hAB_union] at hwF
          rcases Finset.mem_union.mp hwF with hwA | hwB
          · left
            exact ⟨eA.symm ⟨w, hwA⟩, by simp [x]⟩
          · right
            exact ⟨eB.symm ⟨w, hwB⟩, by simp [y]⟩
      rw [himg]
      exact isIntInterval_image_dist_of_isSharingSet r hT
    have hineq := int_interval_prod_ineq hst x y hint
    have hprod_A : ∀ g : V → ℝ, (∏ z ∈ A, g z) = ∏ i : Fin s, g (eA i).1 := by
      intro g
      rw [← Finset.prod_coe_sort A g]
      exact (Equiv.prod_comp eA fun u : A ↦ g u.1).symm
    have hprod_B : ∀ g : V → ℝ, (∏ z ∈ B, g z) = ∏ j : Fin t, g (eB j).1 := by
      intro g
      rw [← Finset.prod_coe_sort B g]
      exact (Equiv.prod_comp eB fun u : B ↦ g u.1).symm
    have hden_pos : (0 : ℝ) < (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1)) :=
      mul_pos (Finset.prod_pos fun _ _ ↦ by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)
    have hdiv := div_le_div_of_nonneg_right hineq hden_pos.le
    have hlhs_div :
        ((∏ i, (x i : ℝ)) * (∏ j, ((y j : ℝ) + 1))) /
          ((∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1))) = distProd G r A := by
      have hy1_ne : (∏ j, ((y j : ℝ) + 1)) ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ by positivity).ne'
      rw [mul_div_mul_right _ _ hy1_ne, ← Finset.prod_div_distrib, Connected.distProd_eq hG r A,
        hprod_A (fun z ↦ (G.dist r z : ℝ) / ((G.dist r z : ℝ) + 1))]
    have hrhs_div :
        ((s : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, (x i : ℝ)) * (∏ j, (y j : ℝ)) +
          (t : ℝ) / ((s : ℝ) + (t : ℝ)) * (∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1))) /
          ((∏ i, ((x i : ℝ) + 1)) * (∏ j, ((y j : ℝ) + 1))) =
        ((s : ℝ) / (F.card : ℝ)) * distProd G r A * distProd G r B +
          ((t : ℝ) / (F.card : ℝ)) * 1 := by
      have hx1_ne : (∏ i, ((x i : ℝ) + 1)) ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ by positivity).ne'
      have hy1_ne : (∏ j, ((y j : ℝ) + 1)) ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ by positivity).ne'
      have hcard_r : (F.card : ℝ) = (s : ℝ) + (t : ℝ) := by exact_mod_cast hcard_F
      have hpA : distProd G r A = (∏ i, (x i : ℝ)) / (∏ i, ((x i : ℝ) + 1)) := by
        rw [← Finset.prod_div_distrib, Connected.distProd_eq hG r A,
          hprod_A (fun z ↦ (G.dist r z : ℝ) / ((G.dist r z : ℝ) + 1))]
      have hpB : distProd G r B = (∏ j, (y j : ℝ)) / (∏ j, ((y j : ℝ) + 1)) := by
        rw [← Finset.prod_div_distrib, Connected.distProd_eq hG r B,
          hprod_B (fun z ↦ (G.dist r z : ℝ) / ((G.dist r z : ℝ) + 1))]
      rw [add_div, hpA, hpB, ← hcard_r]
      field_simp
    rw [hlhs_div, hrhs_div, mul_one] at hdiv
    have hS_decomp : distProd G r S = distProd G r (S \ F) * distProd G r A := by
      have hdisj : Disjoint (S \ F) A := Finset.disjoint_sdiff_inter S F
      have hu : (S \ F) ∪ A = S := Finset.sdiff_union_inter S F
      conv_lhs => rw [← hu]
      exact distProd_union_disjoint G r hdisj
    have hSUF_decomp :
        distProd G r (S ∪ F) = distProd G r (S \ F) * (distProd G r A * distProd G r B) := by
      have hdisj1 : Disjoint (S \ F) F := Finset.sdiff_disjoint
      have hu1 : (S \ F) ∪ F = S ∪ F := Finset.sdiff_union_self_eq_union
      rw [← hu1, distProd_union_disjoint G r hdisj1, ← hAB_union,
        distProd_union_disjoint G r hAB_disj]
    have hSF_nonneg : 0 ≤ distProd G r (S \ F) := distProd_nonneg G r (S \ F)
    have hmul := mul_le_mul_of_nonneg_left hdiv hSF_nonneg
    rw [hS_decomp, hSUF_decomp]
    dsimp [s, t, A, B] at hmul ⊢
    linarith

/-- On a connected graph `G`, a single general sharing step preserves $r$-feasibility. -/
theorem IsFeasible.of_isSharingStep {G : SimpleGraph V} (hG : Connected G) {r : V}
    {w₀ w : V → ℝ≥0} (hw₀ : IsFeasible G r w₀) (hstep : IsSharingStep G w₀ w) :
    IsFeasible G r w := by
  classical
  rw [isSharingStep_def] at hstep
  rcases hstep with ⟨T, rfl⟩
  by_cases htot : totalWeightENNReal w₀ = ⊤
  · intro S
    rw [totalWeightENNReal_shareOn, htot]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hpos : 0 < ENNReal.ofReal (1 - distProd G r S) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr (Connected.distProd_lt_one_of_nonempty hG r hne))
      rw [ENNReal.top_mul hpos.ne']
      exact le_top
  · have htot' : totalWeightENNReal (shareOn T.1 w₀) ≠ ⊤ := by
      rwa [totalWeightENNReal_shareOn]
    rw [isFeasible_iff_of_totalWeightENNReal_ne_top htot']
    intro S
    rw [totalWeightENNReal_shareOn]
    have hfeas := (isFeasible_iff_of_totalWeightENNReal_ne_top htot).mp hw₀
    let M : ℝ := (totalWeightENNReal w₀).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    let F : Finset V := T.finite.toFinset
    have hF_coe : (F : Set V) = T.1 := T.finite.coe_toFinset
    have hF_ne : F.Nonempty := by
      obtain ⟨v₀, hv₀⟩ := T.nonempty
      exact ⟨v₀, T.finite.mem_toFinset.mpr hv₀⟩
    have hcomb_w : (finsetWeight (shareOn T.1 w₀) S : ℝ) =
        (((S ∩ F).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S ∪ F) : ℝ) +
          (((F \ S).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S \ F) : ℝ) := by
      rw [← hF_coe]
      exact finsetWeight_shareOn_eq_comb hF_ne w₀ S
    have hb1 : (finsetWeight w₀ (S ∪ F) : ℝ) ≤ M * (1 - distProd G r (S ∪ F)) := hfeas (S ∪ F)
    have hb2 : (finsetWeight w₀ (S \ F) : ℝ) ≤ M * (1 - distProd G r (S \ F)) := hfeas (S \ F)
    have hc1 : 0 ≤ ((S ∩ F).card : ℝ) / (F.card : ℝ) := by positivity
    have hc2 : 0 ≤ ((F \ S).card : ℝ) / (F.card : ℝ) := by positivity
    have hcsum : ((S ∩ F).card : ℝ) / (F.card : ℝ) +
        ((F \ S).card : ℝ) / (F.card : ℝ) = 1 := by
      have hcard_F : F.card = (S ∩ F).card + (F \ S).card := by
        have h := Finset.card_inter_add_card_sdiff F S
        rw [Finset.inter_comm] at h
        exact h.symm
      have hF_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF_ne
      have hcard_r : (F.card : ℝ) = ((S ∩ F).card : ℝ) + ((F \ S).card : ℝ) := by
        exact_mod_cast hcard_F
      rw [← add_div, ← hcard_r, div_self hF_pos.ne']
    have hrho := distProd_comb_ge_of_isSharingSet hG r T.isSharingSet S
    calc (finsetWeight (shareOn T.1 w₀) S : ℝ)
        = (((S ∩ F).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S ∪ F) : ℝ) +
            (((F \ S).card : ℝ) / (F.card : ℝ)) * (finsetWeight w₀ (S \ F) : ℝ) := hcomb_w
      _ ≤ (((S ∩ F).card : ℝ) / (F.card : ℝ)) * (M * (1 - distProd G r (S ∪ F))) +
            (((F \ S).card : ℝ) / (F.card : ℝ)) * (M * (1 - distProd G r (S \ F))) :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 hc1) (mul_le_mul_of_nonneg_left hb2 hc2)
      _ = M * ((((S ∩ F).card : ℝ) / (F.card : ℝ) + ((F \ S).card : ℝ) / (F.card : ℝ)) -
            ((((S ∩ F).card : ℝ) / (F.card : ℝ)) * distProd G r (S ∪ F) +
              (((F \ S).card : ℝ) / (F.card : ℝ)) * distProd G r (S \ F))) := by ring
      _ = M * (1 - ((((S ∩ F).card : ℝ) / (F.card : ℝ)) * distProd G r (S ∪ F) +
            (((F \ S).card : ℝ) / (F.card : ℝ)) * distProd G r (S \ F))) := by rw [hcsum]
      _ ≤ M * (1 - distProd G r S) := by nlinarith

/-- On a connected graph `G` (finite or infinite), if `w₀` is $r$-feasible, then every weight
distribution `w` reachable from `w₀` via general sharing moves is also $r$-feasible. -/
theorem IsFeasible.of_isShareReachable {G : SimpleGraph V} (hG : Connected G) {r : V}
    {w₀ w : V → ℝ≥0} (hw₀ : IsFeasible G r w₀) (hreach : IsShareReachable G w₀ w) :
    IsFeasible G r w := by
  rw [isShareReachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => exact hw₀
  | tail _ hstep ih => exact ih.of_isSharingStep hG hstep

/-- Direct combinatorial proof of the main general-sharing upper bound: on a connected graph `G`
(finite or infinite), if `w` is reachable from $\mathds{1}_{\{r\}}$, then
$w(v) \le \frac{1}{d_G(r, v) + 1}$. -/
theorem weight_le_one_div_dist_add_one_of_isShareReachable {G : SimpleGraph V}
    (hG : Connected G) (r v : V) {w : V → ℝ≥0}
    (hw : IsShareReachable G (unitWeight r) w) :
    (w v : ℝ) ≤ 1 / ((G.dist r v : ℝ) + 1) := by
  have hfeas : IsFeasible G r w := (isFeasible_unitWeight G r).of_isShareReachable hG hw
  have htot : totalWeightENNReal w = 1 := by
    rw [hw.totalWeightENNReal_eq, totalWeightENNReal_unitWeight]
  have htot_ne : totalWeightENNReal w ≠ ⊤ := by simp [htot]
  have hbound := hfeas.apply_le_div_dist_add_one hG htot_ne v
  simpa [htot] using hbound

/-- Limit/approximation proof of the main general-sharing upper bound from the edge-sharing bound
and uniform edge-sharing approximation: for every $\varepsilon > 0$, choosing an edge-reachable `u`
within $\varepsilon$ of `w` yields $w(v) \le \frac{1}{d_G(r, v) + 1} + \varepsilon$, and letting
$\varepsilon \to 0^+$ gives $w(v) \le \frac{1}{d_G(r, v) + 1}$. -/
theorem weight_le_one_div_dist_add_one_of_isShareReachable_via_approx {G : SimpleGraph V}
    (hG : Connected G) (r v : V) {w : V → ℝ≥0}
    (hw : IsShareReachable G (unitWeight r) w) :
    (w v : ℝ) ≤ 1 / ((G.dist r v : ℝ) + 1) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u, hu_reach, hu_approx⟩ := exists_isEdgeShareReachable_approx_of_isShareReachable hw hε
  have hu_bound := weight_le_one_div_dist_add_one_of_isEdgeShareReachable hG r v hu_reach
  linarith [(abs_lt.mp (hu_approx v)).1]

/-- Tightness of the upper bound: on a connected graph `G`, performing a single sharing move on the
vertex support of a shortest path from `r` to `v` produces a distribution `w` satisfying
`IsSharingStep G (unitWeight r) w` and `(w v : ℝ) = 1 / ((G.dist r v : ℝ) + 1)`. -/
theorem exists_isSharingStep_unitWeight_eq_one_div_dist_add_one {G : SimpleGraph V}
    (hG : Connected G) (r v : V) :
    ∃ w : V → ℝ≥0,
      IsSharingStep G (unitWeight r) w ∧ (w v : ℝ) = 1 / ((G.dist r v : ℝ) + 1) := by
  classical
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist r v
  let T : Set V := {x | x ∈ p.support}
  have hT : IsSharingSet G T := isSharingSet_support p
  let F : Finset V := p.support.toFinset
  have hF_coe : (F : Set V) = T := by
    ext x
    simp [F, T]
  have hF_card : F.card = G.dist r v + 1 := by
    rw [List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support, hp_len]
  have hrF : r ∈ F := List.mem_toFinset.mpr p.start_mem_support
  have hvF : v ∈ F := List.mem_toFinset.mpr p.end_mem_support
  refine ⟨shareOn T (unitWeight r), ⟨⟨T, hT⟩, rfl⟩, ?_⟩
  rw [← hF_coe, shareOn_coe_finset_apply_of_mem (unitWeight r) hvF,
    finsetWeight_unitWeight_of_mem hrF, hF_card]
  push_cast
  rfl

/-- On any connected graph `G` (finite or infinite), the maximum achievable weight
`maxWeight G (unitWeight r) v` at `v` starting from $\mathds{1}_{\{r\}}$ equals
$\frac{1}{d_G(r, v) + 1}$. -/
theorem maxWeight_unitWeight_eq_one_div_dist_add_one {G : SimpleGraph V}
    (hG : Connected G) (r v : V) :
    maxWeight G (unitWeight r) v = 1 / ((G.dist r v : ℝ) + 1) := by
  have htot : totalWeightENNReal (unitWeight r) ≠ ⊤ := by simp
  have hbdd := bddAbove_eval_shareReachableSet_of_totalWeightENNReal_ne_top (G := G) htot v
  apply le_antisymm
  · rw [maxWeight_le_iff hbdd]
    intro w hw
    exact weight_le_one_div_dist_add_one_of_isShareReachable hG r v hw
  · obtain ⟨w, hstep, hwv⟩ := exists_isSharingStep_unitWeight_eq_one_div_dist_add_one hG r v
    rw [← hwv]
    exact le_maxWeight_of_isShareReachable hstep.isShareReachable hbdd

end GeneralSharing

end Papers.arxiv_2405_15353
