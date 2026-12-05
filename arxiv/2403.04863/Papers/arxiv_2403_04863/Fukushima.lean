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

public import Papers.arxiv_2403_04863.Beckmann

/-!
# Fukushima Frank-Wolfe and Weighted Fukushima Frank-Wolfe Algorithms

Formalization of the Fukushima Frank-Wolfe (FFW) and Weighted Fukushima Frank-Wolfe (WFFW)
algorithms, directional-derivative selection rules, exponential-smoothing recurrences, and
Beckmann road-network specializations from Igor N. Ignashin and Demyan V. Yarmoshik,
*"Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium distribution
of traffic flows"* (`arXiv:2403.04863v1`).

Vector-space convex-window averages and exponential-smoothing recurrences are developed over an
arbitrary real module `V`, small-weight memory bounds over an arbitrary real normed space `V`, and
normalized directional-derivative comparisons and `L`-smoothness decrease bounds over an arbitrary
real inner-product space `V`, specializing directly to `EuclideanSpace ℝ (RoadEdge Q)`,
`edgeFlowPolytope`, and `beckmannPotential`.

## Main declarations

* **Fukushima sliding-window targets, candidate directions, and initial-lag analysis**:
  `Papers.arxiv_2403_04863.fukushimaMeanTarget` ,
  `Papers.arxiv_2403_04863.fukushimaMeanTarget_zero_right` ,
  `Papers.arxiv_2403_04863.fukushimaMeanTarget_eq_sum_Icc` ,
  `Papers.arxiv_2403_04863.fukushimaMeanTarget_mem_of_convex` ,
  `Papers.arxiv_2403_04863.fukushimaWeightedTarget` ,
  `Papers.arxiv_2403_04863.fukushimaWeightedTarget_zero_of_eq_one` ,
  `Papers.arxiv_2403_04863.fukushimaWeightedTarget_mem_of_convex`,
  `Papers.arxiv_2403_04863.fukushimaMeanTarget_eq_fukushimaWeightedTarget`,
  `Papers.arxiv_2403_04863.fukushimaCandidateDir` ,
  `Papers.arxiv_2403_04863.fukushimaCandidateDir_zero_of_eq_one` ,
  `Papers.arxiv_2403_04863.add_fukushimaCandidateDir` ,
  `Papers.arxiv_2403_04863.fukushimaWindowLag` ,
  `Papers.arxiv_2403_04863.fukushimaWindowLag_le_left` ,
  `Papers.arxiv_2403_04863.fukushimaWindowLag_nonempty_Icc` ,
  `Papers.arxiv_2403_04863.card_Icc_fukushimaWindowLag`,
  `Papers.arxiv_2403_04863.fukushima_alg3_initial_lag_discrepancy`.
* **Normalized directional-derivative selection rule and one-step smoothness decrease**:
  `Papers.arxiv_2403_04863.fukushimaDirection` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_zero_left` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_zero_right` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_of_le` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_of_gt` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_eq_or_eq` ,
  `Papers.arxiv_2403_04863.add_smul_fukushimaDirection_mem_of_convex`,
  `Papers.arxiv_2403_04863.fukushimaDirection_ne_zero_of_inner_neg`,
  `Papers.arxiv_2403_04863.normalized_inner_fukushimaDirection_le`,
  `Papers.arxiv_2403_04863.inner_fukushimaDirection_neg`,
  `Papers.arxiv_2403_04863.inner_fukushimaDirection_nonpos_of_isMinOn`,
  `Papers.arxiv_2403_04863.inner_fukushimaDirection_neg_iff_of_isMinOn`,
  `Papers.arxiv_2403_04863.lineSearch_le_self` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_smooth_decrease` ,
  `Papers.arxiv_2403_04863.fukushimaDirection_strict_descent_of_smooth`.
* **Weighted Fukushima Frank-Wolfe (WFFW) exponential smoothing**:
  `Papers.arxiv_2403_04863.wffwSmoothStep`, `Papers.arxiv_2403_04863.wffwSmoothStep_zero`,
  `Papers.arxiv_2403_04863.wffwSmoothStep_one` ,
  `Papers.arxiv_2403_04863.wffwSmoothStep_one_sub` ,
  `Papers.arxiv_2403_04863.wffwSmoothStep_mem_of_convex` ,
  `Papers.arxiv_2403_04863.wffwSmoothSeq` ,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_zero`, `Papers.arxiv_2403_04863.wffwSmoothSeq_succ`,
  `Papers.arxiv_2403_04863.wffwDirection`, `Papers.arxiv_2403_04863.wffwDirection_self`,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_eq_closed_form` ,
  `Papers.arxiv_2403_04863.wffw_weights_sum_eq_one` ,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_mem_of_convex`,
  `Papers.arxiv_2403_04863.add_smul_wffwDirection_mem_of_convex`,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_zero_weight` ,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_one_weight` ,
  `Papers.arxiv_2403_04863.wffwDirection_one_weight` ,
  `Papers.arxiv_2403_04863.norm_wffwSmoothSeq_sub_le` .
* **Beckmann `edgeFlowPolytope` specializations and parallel-network witness**:
  `Papers.arxiv_2403_04863.fukushimaWeightedTarget_mem_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.fukushimaStep_mem_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.exists_fukushima_lineSearch_beckmannPotential`,
  `Papers.arxiv_2403_04863.fukushima_beckmannPotential_decrease_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.wffwSmoothSeq_mem_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.wffwStep_mem_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.exists_wffw_lineSearch_beckmannPotential`,
  `Papers.arxiv_2403_04863.exists_nontrivial_fukushima_and_wffw_fin2`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2403.04863v1`):
* Paragraph "Алгоритмы — Fukushima Frank-Wolfe", `\tag{mean directions}` and Algorithm 3
  (`\label{alg::fukushima-frank-wolfe}`, lines 325--361): `fukushimaMeanTarget`,
  `fukushimaWeightedTarget`, `fukushimaCandidateDir`, `fukushimaWindowLag`, `fukushimaDirection`,
  `add_smul_fukushimaDirection_mem_of_convex`, `normalized_inner_fukushimaDirection_le`,
  `inner_fukushimaDirection_neg_iff_of_isMinOn`, `fukushimaDirection_smooth_decrease`,
  `fukushima_alg3_initial_lag_discrepancy`.
* Paragraph "Алгоритмы — Weighted Fukushima Frank-Wolfe", `\tag{exponential smoothing}`,
  `\tag{direction}`, and Algorithm 4 (`\label{alg::weighted-fukushima-frank-wolfe}`, lines
  363--400): `wffwSmoothStep`, `wffwSmoothStep_one_sub`, `wffwSmoothSeq`, `wffwDirection`,
  `wffwSmoothSeq_eq_closed_form`, `wffw_weights_sum_eq_one`, `wffwSmoothSeq_mem_of_convex`,
  `add_smul_wffwDirection_mem_of_convex`, `wffwSmoothSeq_zero_weight`,
  `wffwSmoothSeq_one_weight`.
* Paragraph "Эксперименты — Сравнение WFFW для разных параметров" (lines 634--646):
  `norm_wffwSmoothSeq_sub_le` quantifying the `O(k W D)` initial-trajectory lag for small weight
  parameter `W ∈ [0, 1]`.

## Formalization Notes

* **Algorithm 3, line 341 (`arXiv:2403.04863v1`)**:
  Algorithm 3 initializes the iteration counter at $k = 0$ (line 338) and sets the window lag in
  line 341 to $q = \min(k, l) - 1$, followed in line 342 by $\nu_k = \sum_{i = k - q}^k \mu_i s^i
  - f^k$ with $\sum_{i = k - q}^k \mu_i = 1$ and $\mu_i \ge 0$. Evaluated in $\mathbb{Z}$ at the
  initial iteration $k = 0$ (for any $l \ge 1$), $\min(0, l) - 1 = -1$, so the summation range
  $[k - q, k] = [1, 0]$ is empty and its sum is $0 \neq 1$, making the normalization constraint
  unsatisfiable at $k = 0$ (`Papers.arxiv_2403_04863.fukushima_alg3_initial_lag_discrepancy`).
  Defining the
  0-indexed `l`-vertex window lag as `fukushimaWindowLag k l = min k (l - 1)` (matching Fukushima
  1984 with `l ≥ 1` stored vertices of cardinality `min (k + 1) l`) or using lag `min k l`
  (matching the `l + 1` terms of `\tag{mean directions}` in line 329) ensures $k - q \le k$ and a
  nonempty index window at every iteration $k \ge 0$
  (`Papers.arxiv_2403_04863.fukushimaWindowLag_le_left`,
  `Papers.arxiv_2403_04863.fukushimaWindowLag_nonempty_Icc`).
-/

@[expose] public section

namespace Papers.arxiv_2403_04863

open Finset
open scoped InnerProductSpace

/-! ### Fukushima sliding-window targets, candidate directions, and initial-lag analysis -/

section FukushimaTargets

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Uniform sliding-window average target
$s^k = \frac{1}{l + 1} \left(s_k^{FW} + \sum_{i = 1}^l s_{k - i}^{FW}\right)$
from `\tag{mean directions}` (`arXiv:2403.04863v1`, line 329). -/
noncomputable def fukushimaMeanTarget (sFW : ℕ → V) (k l : ℕ) : V :=
  ((l : ℝ) + 1)⁻¹ • (sFW k + ∑ i ∈ Finset.Icc 1 l, sFW (k - i))

theorem fukushimaMeanTarget_def (sFW : ℕ → V) (k l : ℕ) :
    fukushimaMeanTarget sFW k l =
      ((l : ℝ) + 1)⁻¹ • (sFW k + ∑ i ∈ Finset.Icc 1 l, sFW (k - i)) := rfl

@[simp, grind =]
theorem fukushimaMeanTarget_zero_right (sFW : ℕ → V) (k : ℕ) :
    fukushimaMeanTarget sFW k 0 = sFW k := by
  simp [fukushimaMeanTarget_def]

/-- Reindexing equivalence between the lag-indexed sum in `fukushimaMeanTarget` and the forward
interval sum $\sum_{j = k - l}^k \frac{1}{l + 1} s_j^{FW}$ whenever `l ≤ k`. -/
theorem fukushimaMeanTarget_eq_sum_Icc (sFW : ℕ → V) {k l : ℕ} (hlk : l ≤ k) :
    fukushimaMeanTarget sFW k l =
      ∑ j ∈ Finset.Icc (k - l) k, ((l : ℝ) + 1)⁻¹ • sFW j := by
  rw [fukushimaMeanTarget_def]
  have hbij : (∑ i ∈ Finset.Icc 1 l, sFW (k - i)) =
      ∑ j ∈ Finset.Ico (k - l) k, sFW j := by
    refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_Ico]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨k - j, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intros; rfl
  have hk_sub : k - l ≤ k := Nat.sub_le k l
  have hIco : Finset.Ico (k - l) (k + 1) = Finset.Icc (k - l) k := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hbij, add_comm (sFW k), ← Finset.sum_Ico_succ_top hk_sub, hIco, Finset.smul_sum]

/-- Convex-set membership of `fukushimaMeanTarget sFW k l` whenever `l ≤ k` and every Frank-Wolfe
vertex `sFW m` in the window `Finset.Icc (k - l) k` belongs to `C`. -/
theorem fukushimaMeanTarget_mem_of_convex {C : Set V} (hC : Convex ℝ C) {sFW : ℕ → V}
    {k l : ℕ} (hlk : l ≤ k) (hs : ∀ m ∈ Finset.Icc (k - l) k, sFW m ∈ C) :
    fukushimaMeanTarget sFW k l ∈ C := by
  rw [fukushimaMeanTarget_eq_sum_Icc sFW hlk]
  refine hC.sum_mem (fun m _ ↦ inv_nonneg.mpr (by positivity)) ?_ hs
  rw [Finset.sum_const, Nat.card_Icc]
  have hcard : k + 1 - (k - l) = l + 1 := by omega
  rw [hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- General weighted Fukushima target $\sum_{i = k - q}^k \mu_i s^i$ from Algorithm 3, line 342. -/
def fukushimaWeightedTarget (s : ℕ → V) (μ : ℕ → ℝ) (k q : ℕ) : V :=
  ∑ i ∈ Finset.Icc (k - q) k, μ i • s i

theorem fukushimaWeightedTarget_def (s : ℕ → V) (μ : ℕ → ℝ) (k q : ℕ) :
    fukushimaWeightedTarget s μ k q = ∑ i ∈ Finset.Icc (k - q) k, μ i • s i := rfl

@[simp, grind =]
theorem fukushimaWeightedTarget_zero_of_eq_one (s : ℕ → V) {μ : ℕ → ℝ} {k : ℕ} (hμ : μ k = 1) :
    fukushimaWeightedTarget s μ k 0 = s k := by
  simp [fukushimaWeightedTarget_def, hμ]

/-- Convex-set feasibility of `fukushimaWeightedTarget s μ k q` when the weights `μ` are
nonnegative and sum to `1` over `Finset.Icc (k - q) k`. -/
theorem fukushimaWeightedTarget_mem_of_convex {C : Set V} (hC : Convex ℝ C) {s : ℕ → V}
    {μ : ℕ → ℝ} {k q : ℕ} (hq : ∀ i ∈ Finset.Icc (k - q) k, 0 ≤ μ i)
    (hsum : ∑ i ∈ Finset.Icc (k - q) k, μ i = 1)
    (hs : ∀ i ∈ Finset.Icc (k - q) k, s i ∈ C) :
    fukushimaWeightedTarget s μ k q ∈ C :=
  hC.sum_mem hq hsum hs

/-- Bridge identifying the uniform sliding-window average `fukushimaMeanTarget s k l` as the
special case of `fukushimaWeightedTarget` with constant weights `((l : ℝ) + 1)⁻¹` when `l ≤ k`. -/
theorem fukushimaMeanTarget_eq_fukushimaWeightedTarget (s : ℕ → V) {k l : ℕ} (hlk : l ≤ k) :
    fukushimaMeanTarget s k l =
      fukushimaWeightedTarget s (fun _ ↦ ((l : ℝ) + 1)⁻¹) k l :=
  fukushimaMeanTarget_eq_sum_Icc s hlk

/-- Candidate Fukushima search direction $\nu_k = \sum_{i = k - q}^k \mu_i s^i - f^k$ from
Algorithm 3, line 342. -/
def fukushimaCandidateDir (fCurr : V) (s : ℕ → V) (μ : ℕ → ℝ) (k q : ℕ) : V :=
  fukushimaWeightedTarget s μ k q - fCurr

theorem fukushimaCandidateDir_def (fCurr : V) (s : ℕ → V) (μ : ℕ → ℝ) (k q : ℕ) :
    fukushimaCandidateDir fCurr s μ k q = fukushimaWeightedTarget s μ k q - fCurr := rfl

@[simp, grind =]
theorem fukushimaCandidateDir_zero_of_eq_one (fCurr : V) (s : ℕ → V) {μ : ℕ → ℝ} {k : ℕ}
    (hμ : μ k = 1) :
    fukushimaCandidateDir fCurr s μ k 0 = s k - fCurr := by
  simp [fukushimaCandidateDir_def, hμ]

@[simp, grind =]
theorem add_fukushimaCandidateDir (fCurr : V) (s : ℕ → V) (μ : ℕ → ℝ) (k q : ℕ) :
    fCurr + fukushimaCandidateDir fCurr s μ k q = fukushimaWeightedTarget s μ k q :=
  add_sub_cancel _ _

/-- Repaired nonnegative window lag `min k (l - 1)` for a 0-indexed `l`-vertex storage window in
Algorithm 3, ensuring `k - q ≤ k` for every iteration `k ≥ 0`. -/
def fukushimaWindowLag (k l : ℕ) : ℕ := min k (l - 1)

theorem fukushimaWindowLag_def (k l : ℕ) : fukushimaWindowLag k l = min k (l - 1) := rfl

@[simp, grind =]
theorem fukushimaWindowLag_zero_left (l : ℕ) : fukushimaWindowLag 0 l = 0 := by
  simp [fukushimaWindowLag_def]

@[simp, grind =]
theorem fukushimaWindowLag_zero_right (k : ℕ) : fukushimaWindowLag k 0 = 0 := by
  simp [fukushimaWindowLag_def]

@[simp, grind =]
theorem fukushimaWindowLag_one_right (k : ℕ) : fukushimaWindowLag k 1 = 0 := by
  simp [fukushimaWindowLag_def]

/-- `fukushimaWindowLag k l` never exceeds the current iteration index `k`. -/
theorem fukushimaWindowLag_le_left (k l : ℕ) : fukushimaWindowLag k l ≤ k :=
  Nat.min_le_left k (l - 1)

/-- For every `k` and `l`, the index window `Finset.Icc (k - fukushimaWindowLag k l) k` is
nonempty because it contains `k`. -/
theorem fukushimaWindowLag_nonempty_Icc (k l : ℕ) :
    (Finset.Icc (k - fukushimaWindowLag k l) k).Nonempty :=
  ⟨k, Finset.mem_Icc.mpr ⟨Nat.sub_le k _, le_rfl⟩⟩

/-- When `1 ≤ l`, the index window `Finset.Icc (k - fukushimaWindowLag k l) k` contains exactly
`min (k + 1) l` stored vertices. -/
theorem card_Icc_fukushimaWindowLag (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (Finset.Icc (k - fukushimaWindowLag k l) k).card = min (k + 1) l := by
  rw [Nat.card_Icc, fukushimaWindowLag_def]
  omega

/-- **Discrepancy witness for Algorithm 3, line 341 at `k = 0`.** Evaluated in `ℤ` at the initial
iteration `k = 0` for any `1 ≤ l`, the printed formula `q = min(k, l) - 1` equals `-1`, making the
summation interval `Finset.Icc (k - q) k` empty and preventing any weight family `μ : ℤ → ℝ` from
satisfying `∑ i ∈ Finset.Icc (k - q) k, μ i = 1`; by contrast, `fukushimaWindowLag 0 l` yields a
window of size `min 1 l = 1`. -/
theorem fukushima_alg3_initial_lag_discrepancy {l : ℕ} (hl : 1 ≤ l) :
    let qPrinted : ℤ := min (0 : ℤ) (l : ℤ) - 1
    qPrinted = -1 ∧
    Finset.Icc ((0 : ℤ) - qPrinted) 0 = ∅ ∧
    (¬ ∃ μ : ℤ → ℝ, ∑ i ∈ Finset.Icc ((0 : ℤ) - qPrinted) 0, μ i = 1) ∧
    (Finset.Icc (0 - fukushimaWindowLag 0 l) 0).card = min 1 l ∧
    min 1 l = 1 := by
  have hl0 : (0 : ℤ) ≤ (l : ℤ) := Nat.cast_nonneg l
  have hq : min (0 : ℤ) (l : ℤ) - 1 = -1 := by rw [min_eq_left hl0]; ring
  have hemp : Finset.Icc ((0 : ℤ) - (min (0 : ℤ) (l : ℤ) - 1)) 0 = ∅ := by
    rw [hq]
    simp
  refine ⟨hq, hemp, ?_, card_Icc_fukushimaWindowLag 0 hl, Nat.min_eq_left hl⟩
  rintro ⟨μ, hμ⟩
  rw [hemp, Finset.sum_empty] at hμ
  exact zero_ne_one hμ

end FukushimaTargets

/-! ### Normalized directional-derivative selection rule and one-step smoothness decrease -/

section FukushimaDirection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Guarded normalized directional-derivative selection rule from Algorithm 3 (lines 346--353):
selects the averaged candidate direction `ν` when `ν ≠ 0`, `w ≠ 0`, and
`⟪g, ν⟫_ℝ / ‖ν‖ ≤ ⟪g, w⟫_ℝ / ‖w‖`, and falls back to the Frank-Wolfe direction `w` otherwise. -/
noncomputable def fukushimaDirection (g ν w : V) : V := by
  classical exact if ν ≠ 0 ∧ w ≠ 0 ∧ ⟪g, ν⟫_ℝ / ‖ν‖ ≤ ⟪g, w⟫_ℝ / ‖w‖ then ν else w

theorem fukushimaDirection_def (g ν w : V) :
    fukushimaDirection g ν w =
      (by classical exact if ν ≠ 0 ∧ w ≠ 0 ∧ ⟪g, ν⟫_ℝ / ‖ν‖ ≤ ⟪g, w⟫_ℝ / ‖w‖ then ν else w) := rfl

@[simp, grind =]
theorem fukushimaDirection_zero_left (g w : V) : fukushimaDirection g 0 w = w := by
  classical simp [fukushimaDirection_def]

@[simp, grind =]
theorem fukushimaDirection_zero_right (g ν : V) : fukushimaDirection g ν 0 = 0 := by
  classical simp [fukushimaDirection_def]

/-- When `ν ≠ 0`, `w ≠ 0`, and `ν` achieves at least as steep a normalized directional derivative
as `w`, `fukushimaDirection` selects `ν`. -/
theorem fukushimaDirection_of_le {g ν w : V} (hν : ν ≠ 0) (hw : w ≠ 0)
    (hle : ⟪g, ν⟫_ℝ / ‖ν‖ ≤ ⟪g, w⟫_ℝ / ‖w‖) :
    fukushimaDirection g ν w = ν := by
  classical simp [fukushimaDirection_def, hν, hw, hle]

/-- When `w` has a strictly steeper normalized directional derivative than `ν`,
`fukushimaDirection` selects `w`. -/
theorem fukushimaDirection_of_gt {g ν w : V} (hgt : ⟪g, w⟫_ℝ / ‖w‖ < ⟪g, ν⟫_ℝ / ‖ν‖) :
    fukushimaDirection g ν w = w := by
  classical
  rw [fukushimaDirection_def, ite_eq_right_iff]
  rintro ⟨-, -, hle⟩
  exact False.elim (not_le_of_gt hgt hle)

/-- `fukushimaDirection g ν w` is always either `ν` or `w`. -/
theorem fukushimaDirection_eq_or_eq (g ν w : V) :
    fukushimaDirection g ν w = ν ∨ fukushimaDirection g ν w = w := by
  classical
  rw [fukushimaDirection_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Convex-set feasibility of the Fukushima line-search step.** If `C` is convex, `fCurr ∈ C`,
both candidate endpoints `fCurr + ν` and `fCurr + w` belong to `C`, and `γ ∈ [0, 1]`, then
`fCurr + γ • fukushimaDirection g ν w ∈ C`. -/
theorem add_smul_fukushimaDirection_mem_of_convex {C : Set V} (hC : Convex ℝ C)
    {fCurr g ν w : V} {γ : ℝ} (hf : fCurr ∈ C) (hν : fCurr + ν ∈ C) (hw : fCurr + w ∈ C)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    fCurr + γ • fukushimaDirection g ν w ∈ C := by
  have hseg : ∀ u : V, fCurr + u ∈ C → fCurr + γ • u ∈ C := fun u hu ↦ by
    have heq : fCurr + γ • u = (1 - γ) • fCurr + γ • (fCurr + u) := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [heq]
    exact hC hf hu (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel 1 γ)
  rcases fukushimaDirection_eq_or_eq g ν w with hd | hd <;> rw [hd]
  · exact hseg ν hν
  · exact hseg w hw

/-- Whenever `⟪g, w⟫_ℝ < 0`, both `w` and `fukushimaDirection g ν w` are nonzero. -/
theorem fukushimaDirection_ne_zero_of_inner_neg {g : V} (ν : V) {w : V} (hw_neg : ⟪g, w⟫_ℝ < 0) :
    w ≠ 0 ∧ fukushimaDirection g ν w ≠ 0 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_neg
  refine ⟨hw_ne, ?_⟩
  classical
  rw [fukushimaDirection_def]
  split_ifs with h
  · exact h.1
  · exact hw_ne

/-- **Normalized slope improvement.** For every `g, ν, w : V`, the normalized directional
derivative along `fukushimaDirection g ν w` is at most `⟪g, w⟫_ℝ / ‖w‖`. -/
theorem normalized_inner_fukushimaDirection_le (g ν w : V) :
    ⟪g, fukushimaDirection g ν w⟫_ℝ / ‖fukushimaDirection g ν w‖ ≤ ⟪g, w⟫_ℝ / ‖w‖ := by
  classical
  rw [fukushimaDirection_def]
  split_ifs with h
  · exact h.2.2
  · exact le_rfl

/-- **Strict descent preservation.** Whenever `⟪g, w⟫_ℝ < 0`, `fukushimaDirection g ν w` is a
strict descent direction (`⟪g, fukushimaDirection g ν w⟫_ℝ < 0`). -/
theorem inner_fukushimaDirection_neg {g : V} (ν : V) {w : V} (hw_neg : ⟪g, w⟫_ℝ < 0) :
    ⟪g, fukushimaDirection g ν w⟫_ℝ < 0 := by
  obtain ⟨hw_ne, hd_ne⟩ := fukushimaDirection_ne_zero_of_inner_neg ν hw_neg
  have hslope_lt : ⟪g, fukushimaDirection g ν w⟫_ℝ / ‖fukushimaDirection g ν w‖ < 0 :=
    (normalized_inner_fukushimaDirection_le g ν w).trans_lt
      (div_neg_of_neg_of_pos hw_neg (norm_pos_iff.mpr hw_ne))
  have hd_pos : 0 < ‖fukushimaDirection g ν w‖ := norm_pos_iff.mpr hd_ne
  exact (div_lt_iff₀ hd_pos).mp hslope_lt |>.trans_eq (zero_mul _)

/-- When `sFW` minimizes `y ↦ ⟪g, y⟫_ℝ` on `C` and `fCurr ∈ C`, the directional derivative along
`fukushimaDirection g ν (sFW - fCurr)` is unconditionally nonpositive for every candidate `ν`. -/
theorem inner_fukushimaDirection_nonpos_of_isMinOn {C : Set V} {g fCurr sFW : V} (ν : V)
    (hf : fCurr ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    ⟪g, fukushimaDirection g ν (sFW - fCurr)⟫_ℝ ≤ 0 := by
  have hw_le : ⟪g, sFW - fCurr⟫_ℝ ≤ 0 := by
    rw [inner_sub_right (𝕜 := ℝ), sub_nonpos]
    exact hmin hf
  rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
  · exact (inner_fukushimaDirection_neg ν hw_lt).le
  · classical
    rw [fukushimaDirection_def]
    split_ifs with h
    · have hslope : ⟪g, ν⟫_ℝ / ‖ν‖ ≤ 0 := by
        simpa [hw_eq] using h.2.2
      have hpos : 0 < ‖ν‖ := norm_pos_iff.mpr h.1
      have hmul := mul_nonpos_of_nonpos_of_nonneg hslope hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
    · exact hw_eq.le

/-- **Stationarity equivalence for `fukushimaDirection`.** When `sFW` minimizes `y ↦ ⟪g, y⟫_ℝ` on
`C`, `fCurr ∈ C`, and `qTarget ∈ C`, `fukushimaDirection g (qTarget - fCurr) (sFW - fCurr)` is a
strict descent direction if and only if the Frank-Wolfe direction `sFW - fCurr` is a strict descent
direction (i.e., `fCurr` is not a first-order stationary point on `C`). -/
theorem inner_fukushimaDirection_neg_iff_of_isMinOn {C : Set V} {g fCurr sFW qTarget : V}
    (hf : fCurr ∈ C) (hq : qTarget ∈ C) (hmin : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C sFW) :
    ⟪g, fukushimaDirection g (qTarget - fCurr) (sFW - fCurr)⟫_ℝ < 0 ↔
      ⟪g, sFW - fCurr⟫_ℝ < 0 := by
  refine ⟨fun hd_neg ↦ ?_, inner_fukushimaDirection_neg (qTarget - fCurr)⟩
  have hw_le : ⟪g, sFW - fCurr⟫_ℝ ≤ 0 := by
    rw [inner_sub_right (𝕜 := ℝ), sub_nonpos]
    exact hmin hf
  rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
  · exact hw_lt
  · exfalso
    have hq_nonneg : 0 ≤ ⟪g, qTarget - fCurr⟫_ℝ := by
      have h1 : ⟪g, sFW⟫_ℝ ≤ ⟪g, qTarget⟫_ℝ := hmin hq
      have h2 : ⟪g, sFW⟫_ℝ = ⟪g, fCurr⟫_ℝ :=
        sub_eq_zero.mp (inner_sub_right (𝕜 := ℝ) g sFW fCurr ▸ hw_eq)
      rw [inner_sub_right (𝕜 := ℝ)]
      linarith
    have hd_nonneg : 0 ≤ ⟪g, fukushimaDirection g (qTarget - fCurr) (sFW - fCurr)⟫_ℝ := by
      rcases fukushimaDirection_eq_or_eq g (qTarget - fCurr) (sFW - fCurr) with hd | hd <;> rw [hd]
      · exact hq_nonneg
      · exact hw_eq.symm.le
    exact not_lt_of_ge hd_nonneg hd_neg

/-- **Unconditional exact line-search non-increase.** Any exact line-search minimizer `γk` of
`γ ↦ Ψ (fCurr + γ • d)` over `[0, 1]` satisfies `Ψ (fCurr + γk • d) ≤ Ψ fCurr`. -/
theorem lineSearch_le_self {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (Ψ : W → ℝ) (fCurr d : W) {γk : ℝ}
    (hmin : IsMinOn (fun γ ↦ Ψ (fCurr + γ • d)) (Set.Icc 0 1) γk) :
    Ψ (fCurr + γk • d) ≤ Ψ fCurr := by
  simpa using hmin (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)

/-- **One-step `L`-smoothness decrease bound along `fukushimaDirection`.** If `0 < L`,
`⟪g, w⟫_ℝ < 0`, `Ψ` satisfies the quadratic smoothness upper bound along
`d = fukushimaDirection g ν w` on `[0, 1]`, and `γk` minimizes `γ ↦ Ψ (fCurr + γ • d)` over
`[0, 1]`, then
`Ψ (fCurr + γk • d) ≤ Ψ fCurr - min (-⟪g, d⟫_ℝ / 2) ((⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L))`. -/
theorem fukushimaDirection_smooth_decrease {Ψ : V → ℝ} {fCurr g ν w : V} {L γk : ℝ}
    (hL : 0 < L) (hw_neg : ⟪g, w⟫_ℝ < 0)
    (hsmooth : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      Ψ (fCurr + γ • fukushimaDirection g ν w) ≤
        Ψ fCurr + γ * ⟪g, fukushimaDirection g ν w⟫_ℝ +
          L / 2 * γ ^ 2 * ‖fukushimaDirection g ν w‖ ^ 2)
    (hmin : IsMinOn (fun γ ↦ Ψ (fCurr + γ • fukushimaDirection g ν w)) (Set.Icc 0 1) γk) :
    Ψ (fCurr + γk • fukushimaDirection g ν w) ≤
      Ψ fCurr -
        min (-⟪g, fukushimaDirection g ν w⟫_ℝ / 2) ((⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L)) := by
  set d := fukushimaDirection g ν w
  obtain ⟨hw_ne, hd_ne⟩ := fukushimaDirection_ne_zero_of_inner_neg ν hw_neg
  have hd_neg : ⟪g, d⟫_ℝ < 0 := inner_fukushimaDirection_neg ν hw_neg
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hLd_pos : 0 < L * ‖d‖ ^ 2 := mul_pos hL (sq_pos_of_pos hd_norm_pos)
  let γStar : ℝ := min 1 (-⟪g, d⟫_ℝ / (L * ‖d‖ ^ 2))
  have hγStar_mem : γStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg (neg_nonneg.mpr hd_neg.le) hLd_pos.le), min_le_left _ _⟩
  have hstep_le : Ψ (fCurr + γk • d) ≤
      Ψ fCurr + γStar * ⟪g, d⟫_ℝ + L / 2 * γStar ^ 2 * ‖d‖ ^ 2 :=
    (hmin hγStar_mem).trans (hsmooth γStar hγStar_mem)
  rcases le_total (-⟪g, d⟫_ℝ) (L * ‖d‖ ^ 2) with hsmall | hlarge
  · have hdiv_le : -⟪g, d⟫_ℝ / (L * ‖d‖ ^ 2) ≤ 1 := (div_le_one hLd_pos).mpr hsmall
    have hγStar_eq : γStar = -⟪g, d⟫_ℝ / (L * ‖d‖ ^ 2) := min_eq_right hdiv_le
    have hquad_eq : γStar * ⟪g, d⟫_ℝ + L / 2 * γStar ^ 2 * ‖d‖ ^ 2 =
        -((⟪g, d⟫_ℝ / ‖d‖) ^ 2 / (2 * L)) := by
      rw [hγStar_eq]
      have hLne : L ≠ 0 := hL.ne'
      have hdne : ‖d‖ ≠ 0 := hd_norm_pos.ne'
      field_simp [hLne, hdne]
      ring
    have hslope_le : ⟪g, d⟫_ℝ / ‖d‖ ≤ ⟪g, w⟫_ℝ / ‖w‖ :=
      normalized_inner_fukushimaDirection_le g ν w
    have hw_slope_neg : ⟪g, w⟫_ℝ / ‖w‖ < 0 :=
      div_neg_of_neg_of_pos hw_neg (norm_pos_iff.mpr hw_ne)
    have hsq_ge : (⟪g, w⟫_ℝ / ‖w‖) ^ 2 ≤ (⟪g, d⟫_ℝ / ‖d‖) ^ 2 := by
      have habs : -(⟪g, w⟫_ℝ / ‖w‖) ≤ -(⟪g, d⟫_ℝ / ‖d‖) := neg_le_neg hslope_le
      have hnonneg : 0 ≤ -(⟪g, w⟫_ℝ / ‖w‖) := neg_nonneg.mpr hw_slope_neg.le
      have hsq := (sq_le_sq₀ hnonneg (hnonneg.trans habs)).mpr habs
      simpa only [neg_sq] using hsq
    have hdiv_ge : (⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L) ≤ (⟪g, d⟫_ℝ / ‖d‖) ^ 2 / (2 * L) :=
      div_le_div_of_nonneg_right hsq_ge (by positivity)
    have hmin_le : min (-⟪g, d⟫_ℝ / 2) ((⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L)) ≤
        (⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L) := min_le_right _ _
    linarith
  · have hdiv_ge : 1 ≤ -⟪g, d⟫_ℝ / (L * ‖d‖ ^ 2) := (one_le_div hLd_pos).mpr hlarge
    have hγStar_eq : γStar = 1 := min_eq_left hdiv_ge
    have hquad_le : γStar * ⟪g, d⟫_ℝ + L / 2 * γStar ^ 2 * ‖d‖ ^ 2 ≤ ⟪g, d⟫_ℝ / 2 := by
      rw [hγStar_eq]
      linarith
    have hmin_le : min (-⟪g, d⟫_ℝ / 2) ((⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L)) ≤ -⟪g, d⟫_ℝ / 2 :=
      min_le_left _ _
    linarith

/-- **Strict single-step objective descent along `fukushimaDirection`** under `L`-smoothness
whenever `⟪g, w⟫_ℝ < 0`. -/
theorem fukushimaDirection_strict_descent_of_smooth {Ψ : V → ℝ} {fCurr g ν w : V} {L γk : ℝ}
    (hL : 0 < L) (hw_neg : ⟪g, w⟫_ℝ < 0)
    (hsmooth : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
      Ψ (fCurr + γ • fukushimaDirection g ν w) ≤
        Ψ fCurr + γ * ⟪g, fukushimaDirection g ν w⟫_ℝ +
          L / 2 * γ ^ 2 * ‖fukushimaDirection g ν w‖ ^ 2)
    (hmin : IsMinOn (fun γ ↦ Ψ (fCurr + γ • fukushimaDirection g ν w)) (Set.Icc 0 1) γk) :
    Ψ (fCurr + γk • fukushimaDirection g ν w) < Ψ fCurr := by
  have hdec := fukushimaDirection_smooth_decrease hL hw_neg hsmooth hmin
  obtain ⟨hw_ne, -⟩ := fukushimaDirection_ne_zero_of_inner_neg ν hw_neg
  have hd_neg : ⟪g, fukushimaDirection g ν w⟫_ℝ < 0 := inner_fukushimaDirection_neg ν hw_neg
  have h1 : 0 < -⟪g, fukushimaDirection g ν w⟫_ℝ / 2 := by linarith
  have h2 : 0 < (⟪g, w⟫_ℝ / ‖w‖) ^ 2 / (2 * L) :=
    div_pos (sq_pos_of_ne_zero (div_ne_zero hw_neg.ne (norm_ne_zero_iff.mpr hw_ne))) (by positivity)
  linarith [lt_min h1 h2]

end FukushimaDirection

/-! ### Weighted Fukushima Frank-Wolfe (WFFW) exponential smoothing -/

section WeightedFukushima

section DirectionGroup

variable {V : Type*} [AddCommGroup V]

/-- Weighted Fukushima Frank-Wolfe search direction $d^k = Q^k - f^k$ (`\tag{direction}`, line 369;
Algorithm 4, line 382). -/
def wffwDirection (fCurr qCurr : V) : V := qCurr - fCurr

theorem wffwDirection_def (fCurr qCurr : V) : wffwDirection fCurr qCurr = qCurr - fCurr := rfl

@[simp, grind =]
theorem wffwDirection_self (x : V) : wffwDirection x x = 0 := sub_self x

end DirectionGroup

section ModuleTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Single exponential-smoothing target update $Q^k = (1 - W) Q^{k - 1} + W s^k$ from Algorithm 4
(`\label{alg::weighted-fukushima-frank-wolfe}`, line 381). -/
def wffwSmoothStep (W : ℝ) (qPrev sFW : V) : V :=
  (1 - W) • qPrev + W • sFW

theorem wffwSmoothStep_def (W : ℝ) (qPrev sFW : V) :
    wffwSmoothStep W qPrev sFW = (1 - W) • qPrev + W • sFW := rfl

@[simp, grind =]
theorem wffwSmoothStep_zero (qPrev sFW : V) :
    wffwSmoothStep 0 qPrev sFW = qPrev := by
  simp [wffwSmoothStep_def]

@[simp, grind =]
theorem wffwSmoothStep_one (qPrev sFW : V) :
    wffwSmoothStep 1 qPrev sFW = sFW := by
  simp [wffwSmoothStep_def]

/-- Exact equivalence between Algorithm 4's weight `W` and `\tag{exponential smoothing}`'s retention
factor `β` via `W = 1 - β` (line 368). -/
theorem wffwSmoothStep_one_sub (β : ℝ) (qPrev sFW : V) :
    wffwSmoothStep (1 - β) qPrev sFW = β • qPrev + (1 - β) • sFW := by
  rw [wffwSmoothStep_def, sub_sub_cancel]

/-- Convex-set preservation under `wffwSmoothStep W` for `W ∈ [0, 1]`. -/
theorem wffwSmoothStep_mem_of_convex {C : Set V} (hC : Convex ℝ C) {W : ℝ} {qPrev sFW : V}
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hq : qPrev ∈ C) (hs : sFW ∈ C) :
    wffwSmoothStep W qPrev sFW ∈ C :=
  hC hq hs (sub_nonneg.mpr hW.2) hW.1 (sub_add_cancel 1 W)

/-- Exponentially smoothed target sequence $Q^k$ of Algorithm 4 initialized at `q₀` (`Q^0 = f^0`)
and updated by `Q^{k + 1} = (1 - W) Q^k + W s^{k + 1}`. -/
def wffwSmoothSeq (W : ℝ) (q₀ : V) (sFW : ℕ → V) : ℕ → V
  | 0 => q₀
  | k + 1 => wffwSmoothStep W (wffwSmoothSeq W q₀ sFW k) (sFW (k + 1))

theorem wffwSmoothSeq_def (W : ℝ) (q₀ : V) (sFW : ℕ → V) :
    wffwSmoothSeq W q₀ sFW =
      Nat.rec q₀ (fun k qPrev ↦ wffwSmoothStep W qPrev (sFW (k + 1))) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => simp [wffwSmoothSeq, ih]

@[simp, grind =]
theorem wffwSmoothSeq_zero (W : ℝ) (q₀ : V) (sFW : ℕ → V) :
    wffwSmoothSeq W q₀ sFW 0 = q₀ := rfl

@[simp]
theorem wffwSmoothSeq_succ (W : ℝ) (q₀ : V) (sFW : ℕ → V) (k : ℕ) :
    wffwSmoothSeq W q₀ sFW (k + 1) =
      wffwSmoothStep W (wffwSmoothSeq W q₀ sFW k) (sFW (k + 1)) := rfl

/-- **Closed-form exponential-weights expansion of `wffwSmoothSeq`.** For every `W : ℝ` and `k : ℕ`,
$Q^k = (1 - W)^k Q^0 + \sum_{j = 1}^k W (1 - W)^{k - j} s^j$. -/
theorem wffwSmoothSeq_eq_closed_form (W : ℝ) (q₀ : V) (sFW : ℕ → V) (k : ℕ) :
    wffwSmoothSeq W q₀ sFW k =
      (1 - W) ^ k • q₀ + ∑ j ∈ Finset.Icc 1 k, (W * (1 - W) ^ (k - j)) • sFW j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wffwSmoothSeq_succ, wffwSmoothStep_def, ih, smul_add, smul_smul, ← pow_succ',
      Finset.smul_sum]
    have hIcc_Ico : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := fun m ↦ by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hsum_eq : (∑ x ∈ Finset.Icc 1 k, (1 - W) • (W * (1 - W) ^ (k - x)) • sFW x) =
        ∑ j ∈ Finset.Ico 1 (k + 1), (W * (1 - W) ^ (k + 1 - j)) • sFW j := by
      rw [hIcc_Ico k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hexp : k + 1 - j = (k - j) + 1 := by omega
      rw [smul_smul, hexp, pow_succ]
      exact congrArg (· • sFW j) (by ring)
    have hsplit : (∑ j ∈ Finset.Icc 1 (k + 1), (W * (1 - W) ^ (k + 1 - j)) • sFW j) =
        (∑ j ∈ Finset.Ico 1 (k + 1), (W * (1 - W) ^ (k + 1 - j)) • sFW j) + W • sFW (k + 1) := by
      rw [hIcc_Ico (k + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)
          (fun j ↦ (W * (1 - W) ^ (k + 1 - j)) • sFW j)]
      simp
    rw [hsum_eq, hsplit, add_assoc]

/-- **Exact geometric-sum normalization of the WFFW weights.** For all `W : ℝ` and `k : ℕ`,
$(1 - W)^k + \sum_{j = 1}^k W (1 - W)^{k - j} = 1$. -/
theorem wffw_weights_sum_eq_one (W : ℝ) (k : ℕ) :
    (1 - W) ^ k + ∑ j ∈ Finset.Icc 1 k, W * (1 - W) ^ (k - j) = 1 := by
  have hconst : wffwSmoothSeq (V := ℝ) W 1 (fun _ ↦ 1) k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [wffwSmoothSeq_succ, ih, wffwSmoothStep_def]
      simp [smul_eq_mul]
  have h := wffwSmoothSeq_eq_closed_form (V := ℝ) W 1 (fun _ ↦ 1) k
  rw [hconst] at h
  simpa [smul_eq_mul] using h.symm

/-- **Convex-polytope feasibility of `wffwSmoothSeq`.** When `W ∈ [0, 1]`, `C` is convex, `q₀ ∈ C`,
and `sFW j ∈ C` for every `j ∈ Finset.Icc 1 k`, `wffwSmoothSeq W q₀ sFW k ∈ C`. -/
theorem wffwSmoothSeq_mem_of_convex {C : Set V} (hC : Convex ℝ C) {W : ℝ} {q₀ : V}
    {sFW : ℕ → V} {k : ℕ} (hW : W ∈ Set.Icc (0 : ℝ) 1) (hq₀ : q₀ ∈ C)
    (hs : ∀ j ∈ Finset.Icc 1 k, sFW j ∈ C) :
    wffwSmoothSeq W q₀ sFW k ∈ C := by
  induction k with
  | zero => exact hq₀
  | succ k ih =>
    rw [wffwSmoothSeq_succ]
    refine wffwSmoothStep_mem_of_convex hC hW (ih fun j hj ↦ hs j ?_) (hs (k + 1) ?_)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc]; omega

/-- **Convex-set feasibility of the WFFW line-search step.** For `W ∈ [0, 1]`, `γ ∈ [0, 1]`,
`fCurr, q₀ ∈ C`, and `sFW j ∈ C` on `Finset.Icc 1 k`,
`fCurr + γ • wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k) ∈ C`. -/
theorem add_smul_wffwDirection_mem_of_convex {C : Set V} (hC : Convex ℝ C) {W γ : ℝ}
    {fCurr q₀ : V} {sFW : ℕ → V} {k : ℕ} (hW : W ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hf : fCurr ∈ C) (hq₀ : q₀ ∈ C)
    (hs : ∀ j ∈ Finset.Icc 1 k, sFW j ∈ C) :
    fCurr + γ • wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k) ∈ C := by
  have hq : wffwSmoothSeq W q₀ sFW k ∈ C := wffwSmoothSeq_mem_of_convex hC hW hq₀ hs
  have heq : fCurr + γ • wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k) =
      (1 - γ) • fCurr + γ • wffwSmoothSeq W q₀ sFW k := by
    rw [wffwDirection_def, smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  exact hC hf hq (sub_nonneg.mpr hγ.2) hγ.1 (sub_add_cancel 1 γ)

/-- At `W = 0` (`β = 1`), `wffwSmoothSeq` remains frozen at its initial state `q₀` for all `k`. -/
@[simp, grind =]
theorem wffwSmoothSeq_zero_weight (q₀ : V) (sFW : ℕ → V) (k : ℕ) :
    wffwSmoothSeq 0 q₀ sFW k = q₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- At `W = 1` (`β = 0`), for every `k ≥ 1`, `wffwSmoothSeq 1 q₀ sFW k = sFW k`, recovering the
memoryless Frank-Wolfe target. -/
theorem wffwSmoothSeq_one_weight (q₀ : V) (sFW : ℕ → V) {k : ℕ} (hk : 1 ≤ k) :
    wffwSmoothSeq 1 q₀ sFW k = sFW k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- At `W = 1` (`β = 0`) and `k ≥ 1`, `wffwDirection` equals the standard Frank-Wolfe direction
`sFW k - fCurr`. -/
theorem wffwDirection_one_weight (fCurr q₀ : V) (sFW : ℕ → V) {k : ℕ} (hk : 1 ≤ k) :
    wffwDirection fCurr (wffwSmoothSeq 1 q₀ sFW k) = sFW k - fCurr := by
  rw [wffwSmoothSeq_one_weight q₀ sFW hk, wffwDirection_def]

end ModuleTheory

section NormedMemoryBound

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

private lemma one_sub_pow_ge_one_sub_mul {W : ℝ} (hW : W ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    1 - (k : ℝ) * W ≤ (1 - W) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1W : 0 ≤ 1 - W := sub_nonneg.mpr hW.2
    have hmul := mul_le_mul_of_nonneg_right ih h1W
    have hexp : (1 - (k : ℝ) * W) * (1 - W) = 1 - ((k : ℝ) + 1) * W + (k : ℝ) * W ^ 2 := by ring
    have hsq : 0 ≤ (k : ℝ) * W ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg W)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Small-weight initial-memory bound for WFFW (`arXiv:2403.04863v1`, lines 645--646).** When
`W ∈ [0, 1]` and every Frank-Wolfe vertex `sFW j` (`1 ≤ j ≤ k`) lies within distance `D` of the
initial target `q₀`, the smoothed target `wffwSmoothSeq W q₀ sFW k` stays within
`(1 - (1 - W) ^ k) * D ≤ k * W * D` of `q₀`, quantifying the initial trajectory lag observed when
`W` is very small. -/
theorem norm_wffwSmoothSeq_sub_le {W D : ℝ} {q₀ : V} {sFW : ℕ → V} {k : ℕ}
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    (hs : ∀ j ∈ Finset.Icc 1 k, ‖sFW j - q₀‖ ≤ D) :
    ‖wffwSmoothSeq W q₀ sFW k - q₀‖ ≤ (1 - (1 - W) ^ k) * D ∧
    (1 - (1 - W) ^ k) * D ≤ (k : ℝ) * W * D := by
  have h1W : 0 ≤ 1 - W := sub_nonneg.mpr hW.2
  have hdiff : wffwSmoothSeq W q₀ sFW k - q₀ =
      ∑ j ∈ Finset.Icc 1 k, (W * (1 - W) ^ (k - j)) • (sFW j - q₀) := by
    rw [wffwSmoothSeq_eq_closed_form]
    have hq : q₀ = ((1 - W) ^ k + ∑ j ∈ Finset.Icc 1 k, W * (1 - W) ^ (k - j)) • q₀ := by
      rw [wffw_weights_sum_eq_one, one_smul]
    conv_lhs => rhs; rw [hq]
    rw [add_smul, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hnorm : ‖wffwSmoothSeq W q₀ sFW k - q₀‖ ≤ (1 - (1 - W) ^ k) * D := by
    rw [hdiff]
    calc ‖∑ j ∈ Finset.Icc 1 k, (W * (1 - W) ^ (k - j)) • (sFW j - q₀)‖
        ≤ ∑ j ∈ Finset.Icc 1 k, ‖(W * (1 - W) ^ (k - j)) • (sFW j - q₀)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 k, (W * (1 - W) ^ (k - j)) * ‖sFW j - q₀‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hW.1 (pow_nonneg h1W _))]
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (W * (1 - W) ^ (k - j)) * D :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hs j hj) (mul_nonneg hW.1 (pow_nonneg h1W _))
      _ = (1 - (1 - W) ^ k) * D := by
          rw [← Finset.sum_mul]
          exact congrArg (· * D) (by linarith [wffw_weights_sum_eq_one W k])
  have hlin : (1 - (1 - W) ^ k) * D ≤ (k : ℝ) * W * D := by
    have hpow := one_sub_pow_ge_one_sub_mul hW k
    exact mul_le_mul_of_nonneg_right (by linarith) hD
  exact ⟨hnorm, hlin⟩

end NormedMemoryBound

end WeightedFukushima

/-! ### Beckmann `edgeFlowPolytope` specializations and parallel-network witness -/

section BeckmannSpecializations

section PolytopeFeasibility

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]

/-- Weighted Fukushima sliding-window target feasibility on `edgeFlowPolytope Q O D d`. -/
theorem fukushimaWeightedTarget_mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {s : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {μ : ℕ → ℝ} {k q : ℕ}
    (hq : ∀ i ∈ Finset.Icc (k - q) k, 0 ≤ μ i)
    (hsum : ∑ i ∈ Finset.Icc (k - q) k, μ i = 1)
    (hs : ∀ i ∈ Finset.Icc (k - q) k, s i ∈ edgeFlowPolytope Q O D d) :
    fukushimaWeightedTarget s μ k q ∈ edgeFlowPolytope Q O D d :=
  fukushimaWeightedTarget_mem_of_convex (convex_edgeFlowPolytope O D d) hq hsum hs

/-- Feasibility of the Weighted Fukushima Frank-Wolfe smoothed target `wffwSmoothSeq W q₀ sFW k` on
`edgeFlowPolytope Q O D d`. -/
theorem wffwSmoothSeq_mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {W : ℝ} {q₀ : EuclideanSpace ℝ (RoadEdge Q)}
    {sFW : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hq₀ : q₀ ∈ edgeFlowPolytope Q O D d)
    (hs : ∀ j ∈ Finset.Icc 1 k, sFW j ∈ edgeFlowPolytope Q O D d) :
    wffwSmoothSeq W q₀ sFW k ∈ edgeFlowPolytope Q O D d :=
  wffwSmoothSeq_mem_of_convex (convex_edgeFlowPolytope O D d) hW hq₀ hs

/-- Feasibility of the Weighted Fukushima Frank-Wolfe line-search iterate
`fCurr + γ • wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k)` on `edgeFlowPolytope Q O D d`. -/
theorem wffwStep_mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {W γ : ℝ} {fCurr q₀ : EuclideanSpace ℝ (RoadEdge Q)}
    {sFW : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hW : W ∈ Set.Icc (0 : ℝ) 1) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (hf : fCurr ∈ edgeFlowPolytope Q O D d) (hq₀ : q₀ ∈ edgeFlowPolytope Q O D d)
    (hs : ∀ j ∈ Finset.Icc 1 k, sFW j ∈ edgeFlowPolytope Q O D d) :
    fCurr + γ • wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k) ∈ edgeFlowPolytope Q O D d :=
  add_smul_wffwDirection_mem_of_convex (convex_edgeFlowPolytope O D d) hW hγ hf hq₀ hs

end PolytopeFeasibility

section FiniteNetworkLineSearch

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Feasibility of the Fukushima Frank-Wolfe line-search iterate
`fCurr + γ • fukushimaDirection g (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr)` on
`edgeFlowPolytope Q O D d`. -/
theorem fukushimaStep_mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {fCurr g sFW : EuclideanSpace ℝ (RoadEdge Q)}
    {s : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {μVec : ℕ → ℝ} {k q : ℕ} {γ : ℝ}
    (hf : fCurr ∈ edgeFlowPolytope Q O D d)
    (hsFW : sFW ∈ edgeFlowPolytope Q O D d)
    (hq : ∀ i ∈ Finset.Icc (k - q) k, 0 ≤ μVec i)
    (hsum : ∑ i ∈ Finset.Icc (k - q) k, μVec i = 1)
    (hs : ∀ i ∈ Finset.Icc (k - q) k, s i ∈ edgeFlowPolytope Q O D d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    fCurr + γ • fukushimaDirection g (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr) ∈
      edgeFlowPolytope Q O D d := by
  refine add_smul_fukushimaDirection_mem_of_convex (convex_edgeFlowPolytope O D d) hf ?_ ?_ hγ
  · rw [add_fukushimaCandidateDir]
    exact fukushimaWeightedTarget_mem_edgeFlowPolytope hq hsum hs
  · rwa [add_sub_cancel]

private lemma continuousOn_beckmannPotential_lineSegment {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ} (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ)
    {fCurr dir : EuclideanSpace ℝ (RoadEdge Q)}
    (hseg : ∀ γ ∈ Set.Icc (0 : ℝ) 1, fCurr + γ • dir ∈ edgeFlowPolytope Q O D d) :
    ContinuousOn (fun γ : ℝ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • dir))
      (Set.Icc 0 1) := by
  have hcont_aff : Continuous (fun γ : ℝ ↦ fCurr + γ • dir) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (continuousOn_beckmannPotential hfBar hμ).comp hcont_aff.continuousOn fun γ hγ ↦
    edgeFlowPolytope_subset_nonnegOrthant O D d (hseg γ hγ)

/-- **Existence of an exact Fukushima Frank-Wolfe line-search step on `edgeFlowPolytope`.** Under
positive BPR capacities `fBar > 0` and `0 < μ`, there exists `γk ∈ [0, 1]` minimizing
`γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • d)` over `[0, 1]`, producing a feasible next flow
in `edgeFlowPolytope Q O D d` that does not increase `beckmannPotential`. -/
theorem exists_fukushima_lineSearch_beckmannPotential {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ} (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ)
    {fCurr sFW : EuclideanSpace ℝ (RoadEdge Q)}
    {s : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {μVec : ℕ → ℝ} {k q : ℕ}
    (hf : fCurr ∈ edgeFlowPolytope Q O D d)
    (hsFW : sFW ∈ edgeFlowPolytope Q O D d)
    (hq : ∀ i ∈ Finset.Icc (k - q) k, 0 ≤ μVec i)
    (hsum : ∑ i ∈ Finset.Icc (k - q) k, μVec i = 1)
    (hs : ∀ i ∈ Finset.Icc (k - q) k, s i ∈ edgeFlowPolytope Q O D d) :
    let dir := fukushimaDirection (bprTravelTime tBar fBar ρ μ fCurr)
      (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr)
    ∃ γk ∈ Set.Icc (0 : ℝ) 1,
      fCurr + γk • dir ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (fun γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • dir)) (Set.Icc 0 1) γk ∧
      beckmannPotential tBar fBar ρ μ (fCurr + γk • dir) ≤
        beckmannPotential tBar fBar ρ μ fCurr := by
  let dir := fukushimaDirection (bprTravelTime tBar fBar ρ μ fCurr)
    (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr)
  have hseg : ∀ γ ∈ Set.Icc (0 : ℝ) 1, fCurr + γ • dir ∈ edgeFlowPolytope Q O D d :=
    fun γ hγ ↦ fukushimaStep_mem_edgeFlowPolytope hf hsFW hq hsum hs hγ
  have hcont := continuousOn_beckmannPotential_lineSegment (tBar := tBar) (ρ := ρ)
    hfBar hμ hseg
  obtain ⟨γk, hγk_mem, hγk_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont
  exact ⟨γk, hγk_mem, hseg γk hγk_mem, hγk_min, lineSearch_le_self _ fCurr dir hγk_min⟩

/-- **Strict single-step Beckmann potential decrease along `fukushimaDirection` on
`edgeFlowPolytope`.** Whenever `0 < μ ≤ 1` and `fCurr ∈ edgeFlowPolytope Q O D d` is not a
stationary point (`⟪τ(fCurr), sFW - fCurr⟫_ℝ < 0`), any exact line-search step along
`fukushimaDirection` strictly decreases `beckmannPotential`. -/
theorem fukushima_beckmannPotential_decrease_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {fCurr sFW : EuclideanSpace ℝ (RoadEdge Q)}
    {s : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {μVec : ℕ → ℝ} {k q : ℕ} {γk : ℝ}
    (hf : fCurr ∈ edgeFlowPolytope Q O D d)
    (hsFW : sFW ∈ edgeFlowPolytope Q O D d)
    (hq : ∀ i ∈ Finset.Icc (k - q) k, 0 ≤ μVec i)
    (hsum : ∑ i ∈ Finset.Icc (k - q) k, μVec i = 1)
    (hs : ∀ i ∈ Finset.Icc (k - q) k, s i ∈ edgeFlowPolytope Q O D d)
    (hw_neg : ⟪bprTravelTime tBar fBar ρ μ fCurr, sFW - fCurr⟫_ℝ < 0)
    (hmin : IsMinOn (fun γ ↦ beckmannPotential tBar fBar ρ μ
      (fCurr + γ • fukushimaDirection (bprTravelTime tBar fBar ρ μ fCurr)
        (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr))) (Set.Icc 0 1) γk) :
    beckmannPotential tBar fBar ρ μ
      (fCurr + γk • fukushimaDirection (bprTravelTime tBar fBar ρ μ fCurr)
        (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr)) <
      beckmannPotential tBar fBar ρ μ fCurr := by
  obtain ⟨L, hL_nonneg, -, hquad⟩ := exists_lipschitz_quad_upper_bound_edgeFlowPolytope O D d
    htBar hfBar hρ hμ hμ1
  let Lpos : ℝ := L + 1
  have hLpos : 0 < Lpos := by linarith
  set dir := fukushimaDirection (bprTravelTime tBar fBar ρ μ fCurr)
    (fukushimaCandidateDir fCurr s μVec k q) (sFW - fCurr)
  refine fukushimaDirection_strict_descent_of_smooth hLpos hw_neg (fun γ hγ ↦ ?_) hmin
  have hmem : fCurr + γ • dir ∈ edgeFlowPolytope Q O D d :=
    fukushimaStep_mem_edgeFlowPolytope hf hsFW hq hsum hs hγ
  have hq_step := hquad fCurr hf (fCurr + γ • dir) hmem
  have hsub : fCurr + γ • dir - fCurr = γ • dir := add_sub_cancel_left fCurr (γ • dir)
  rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.1, mul_pow] at hq_step
  have hle_L : L / 2 * (γ ^ 2 * ‖dir‖ ^ 2) ≤ Lpos / 2 * γ ^ 2 * ‖dir‖ ^ 2 := by
    have hnn : 0 ≤ γ ^ 2 * ‖dir‖ ^ 2 := mul_nonneg (sq_nonneg γ) (sq_nonneg ‖dir‖)
    calc L / 2 * (γ ^ 2 * ‖dir‖ ^ 2)
        ≤ Lpos / 2 * (γ ^ 2 * ‖dir‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by dsimp [Lpos]; linarith) hnn
      _ = Lpos / 2 * γ ^ 2 * ‖dir‖ ^ 2 := by ring
  linarith

/-- **Existence of an exact Weighted Fukushima Frank-Wolfe line-search step on
`edgeFlowPolytope`.** Under positive capacities `fBar > 0`, `0 < μ`, and `W ∈ [0, 1]`, there exists
`γk ∈ [0, 1]` minimizing `γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • d^k)` over `[0, 1]`,
yielding a feasible next edge flow that does not increase `beckmannPotential`. -/
theorem exists_wffw_lineSearch_beckmannPotential {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ W : ℝ} (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ)
    {fCurr q₀ : EuclideanSpace ℝ (RoadEdge Q)}
    {sFW : ℕ → EuclideanSpace ℝ (RoadEdge Q)} {k : ℕ}
    (hW : W ∈ Set.Icc (0 : ℝ) 1)
    (hf : fCurr ∈ edgeFlowPolytope Q O D d) (hq₀ : q₀ ∈ edgeFlowPolytope Q O D d)
    (hs : ∀ j ∈ Finset.Icc 1 k, sFW j ∈ edgeFlowPolytope Q O D d) :
    let dir := wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k)
    ∃ γk ∈ Set.Icc (0 : ℝ) 1,
      fCurr + γk • dir ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (fun γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • dir)) (Set.Icc 0 1) γk ∧
      beckmannPotential tBar fBar ρ μ (fCurr + γk • dir) ≤
        beckmannPotential tBar fBar ρ μ fCurr := by
  let dir := wffwDirection fCurr (wffwSmoothSeq W q₀ sFW k)
  have hseg : ∀ γ ∈ Set.Icc (0 : ℝ) 1, fCurr + γ • dir ∈ edgeFlowPolytope Q O D d :=
    fun γ hγ ↦ wffwStep_mem_edgeFlowPolytope hW hγ hf hq₀ hs
  have hcont := continuousOn_beckmannPotential_lineSegment (tBar := tBar) (ρ := ρ)
    hfBar hμ hseg
  obtain ⟨γk, hγk_mem, hγk_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont
  exact ⟨γk, hγk_mem, hseg γk hγk_mem, hγk_min, lineSearch_le_self _ fCurr dir hγk_min⟩

end FiniteNetworkLineSearch

end BeckmannSpecializations

/-! ### Non-vacuity witness on a two-route parallel road network -/

section Witnesses

private abbrev twoLinkHomFFW (u v : Fin 2) : Type := {_k : Fin 2 // u = 0 ∧ v = 1}

private lemma twoLink_flow_sum_eq_two :
    let O : Finset (Fin 2) := {0}
    let D : Finset (Fin 2) := {1}
    let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 2
    let e₀ : RoadEdge twoLinkHomFFW := ⟨0, 1, ⟨0, rfl, rfl⟩⟩
    let e₁ : RoadEdge twoLinkHomFFW := ⟨0, 1, ⟨1, rfl, rfl⟩⟩
    ∀ y ∈ edgeFlowPolytope twoLinkHomFFW O D d, y e₀ + y e₁ = 2 := by
  intro O D d e₀ e₁ y
  rintro ⟨x, hx, rfl⟩
  let w₀ : {w // w ∈ originDestPairs O D} := ⟨(0, 1), by simp [O, D]⟩
  have huniv : (Finset.univ : Finset (RoadEdge twoLinkHomFFW)) = {e₀, e₁} := by
    ext ⟨u, v, k, hu, hv⟩; subst hu; subst hv; fin_cases k <;> simp [e₀, e₁]
  have he_ne : e₀ ≠ e₁ := by simp [e₀, e₁]
  have h1 : ⟪(WithLp.equiv 2 (RoadEdge twoLinkHomFFW → ℝ)).symm (fun _ ↦ (1 : ℝ)),
      edgeFlowMap twoLinkHomFFW O D x⟫_ℝ = 2 := by
    rw [inner_edgeFlowMap_eq_sum_walkCost]
    have hw_univ : (Finset.univ : Finset {w // w ∈ originDestPairs O D}) = {w₀} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (by
        rcases Finset.mem_product.mp w.2 with ⟨h1, h2⟩
        exact Prod.ext (Finset.mem_singleton.mp h1) (Finset.mem_singleton.mp h2))
    rw [hw_univ, Finset.sum_singleton]
    have hwalk1 : ∀ p ∈ TauCeti.simplePathFinset twoLinkHomFFW 0 1,
        TauCeti.walkCost
          (edgeCostAssignment
            ((WithLp.equiv 2 (RoadEdge twoLinkHomFFW → ℝ)).symm (fun _ ↦ (1 : ℝ)))) p.1 = 1 := by
      intro p _; rcases p with ⟨w, _⟩
      cases w with
      | cons prev a =>
        rcases a with ⟨k, hu, _⟩; subst hu
        cases prev with
        | nil =>
          rw [TauCeti.walkCost_def]
          simp [edgeCostAssignment_apply]
        | cons _ b => exact False.elim (absurd b.2.2 (by decide))
    calc ∑ p ∈ TauCeti.simplePathFinset twoLinkHomFFW 0 1, x ⟨w₀, p⟩ * TauCeti.walkCost _ p.1
        = ∑ p ∈ TauCeti.simplePathFinset twoLinkHomFFW 0 1, x ⟨w₀, p⟩ * 1 :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hwalk1 p hp]
      _ = 2 := by simpa using (hx.1 w₀).symm
  rw [PiLp.inner_apply, huniv, Finset.sum_pair he_ne] at h1
  simpa [RCLike.inner_apply] using h1

/-- **Concrete intended-domain witness on a two-route parallel road network (`Fin 2`, quartic BPR
`μ = 1 / 4`, `ρ = 15 / 100`).** Exhibits a non-degenerate parallel road network and feasible flow
state `fCurr ∈ edgeFlowPolytope Q O D d` on which:
1. The Fukushima candidate direction `ν` from a two-vertex window (`l = 2`, `k = 1`) satisfies
   `ν ≠ 0`, `ν ≠ w` (distinct from the pure Frank-Wolfe direction `w = sFW 1 - fCurr`), and
   `fukushimaDirection g ν w = ν` (activating the averaged branch), achieves strict directional
   descent, and strictly decreases `beckmannPotential` under exact line search;
2. The Weighted Fukushima Frank-Wolfe direction with `W = 1 / 2 ∈ (0, 1)` is nonzero, distinct from
   `w`, feasible on `edgeFlowPolytope Q O D d`, and admits an exact line-search step on `[0, 1]`. -/
theorem exists_nontrivial_fukushima_and_wffw_fin2 :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (O D : Finset (Fin 2)) (d : Fin 2 × Fin 2 → ℝ)
      (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ)
      (fCurr : EuclideanSpace ℝ (RoadEdge Q))
      (sFW : ℕ → EuclideanSpace ℝ (RoadEdge Q)),
      ρ = 15 / 100 ∧ μ = 1 / 4 ∧
      (∀ e, 0 < tBar e) ∧ (∀ e, 0 < fBar e) ∧
      fCurr ∈ edgeFlowPolytope Q O D d ∧
      (∀ i, sFW i ∈ edgeFlowPolytope Q O D d) ∧
      IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ fCurr, y⟫_ℝ)
        (edgeFlowPolytope Q O D d) (sFW 1) ∧
      (let g := bprTravelTime tBar fBar ρ μ fCurr
       let μVec : ℕ → ℝ := fun _ ↦ 1 / 2
       let qLag := fukushimaWindowLag 1 2
       let ν := fukushimaCandidateDir fCurr sFW μVec 1 qLag
       let w := sFW 1 - fCurr
       let dFFW := fukushimaDirection g ν w
       let dWFFW := wffwDirection fCurr (wffwSmoothSeq (1 / 2) (sFW 0) sFW 1)
       ν ≠ 0 ∧ ν ≠ w ∧ dFFW = ν ∧ ⟪g, dFFW⟫_ℝ < 0 ∧
       (∃ γFFW ∈ Set.Icc (0 : ℝ) 1,
         fCurr + γFFW • dFFW ∈ edgeFlowPolytope Q O D d ∧
         IsMinOn (fun γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • dFFW))
           (Set.Icc 0 1) γFFW ∧
         beckmannPotential tBar fBar ρ μ (fCurr + γFFW • dFFW) <
           beckmannPotential tBar fBar ρ μ fCurr) ∧
       dWFFW ≠ 0 ∧ dWFFW ≠ w ∧
       (∃ γWFFW ∈ Set.Icc (0 : ℝ) 1,
         fCurr + γWFFW • dWFFW ∈ edgeFlowPolytope Q O D d ∧
         IsMinOn (fun γ ↦ beckmannPotential tBar fBar ρ μ (fCurr + γ • dWFFW))
           (Set.Icc 0 1) γWFFW)) := by
  classical
  let O : Finset (Fin 2) := {0}
  let D : Finset (Fin 2) := {1}
  let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 2
  let a₀ : twoLinkHomFFW 0 1 := ⟨0, rfl, rfl⟩
  let a₁ : twoLinkHomFFW 0 1 := ⟨1, rfl, rfl⟩
  let e₀ : RoadEdge twoLinkHomFFW := ⟨0, 1, a₀⟩
  let e₁ : RoadEdge twoLinkHomFFW := ⟨0, 1, a₁⟩
  let tBar : RoadEdge twoLinkHomFFW → ℝ := fun _ ↦ 1
  let fBar : RoadEdge twoLinkHomFFW → ℝ := fun _ ↦ 1
  have htBar : ∀ e, 0 < tBar e := fun _ ↦ zero_lt_one
  have hfBar : ∀ e, 0 < fBar e := fun _ ↦ zero_lt_one
  let w₀ : {w // w ∈ originDestPairs O D} := ⟨(0, 1), by simp [O, D]⟩
  let p₀ : TauCeti.SimplePath twoLinkHomFFW 0 1 := TauCeti.SimplePath.single a₀ (by decide)
  let p₁ : TauCeti.SimplePath twoLinkHomFFW 0 1 := TauCeti.SimplePath.single a₁ (by decide)
  have hroute : ∀ p : TauCeti.SimplePath twoLinkHomFFW 0 1,
      (fun idx : ODPathIndex twoLinkHomFFW O D ↦ if idx = ⟨w₀, p⟩ then (2 : ℝ) else 0) ∈
        pathFlowPolytope twoLinkHomFFW O D d := fun p ↦ by
    refine ⟨fun w ↦ ?_, fun _ ↦ by dsimp only; split_ifs <;> norm_num⟩
    have hw : w = w₀ := Subtype.ext (by
      rcases Finset.mem_product.mp w.2 with ⟨h1, h2⟩
      exact Prod.ext (Finset.mem_singleton.mp h1) (Finset.mem_singleton.mp h2))
    subst hw
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
    rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset twoLinkHomFFW 0 1) p]
    simp [d]
  have hind : ∀ (p : TauCeti.SimplePath twoLinkHomFFW 0 1) (e : RoadEdge twoLinkHomFFW),
      edgeFlowMap twoLinkHomFFW O D (fun idx ↦ if idx = ⟨w₀, p⟩ then 2 else 0) e =
        if e ∈ p.1.arrows then 2 else 0 := fun p e ↦ by
    rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p⟩
      (fun idx _ hne ↦ by simp [hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
    by_cases hm : e ∈ p.1.arrows <;> simp [hm]
  let f₀ := edgeFlowMap twoLinkHomFFW O D (fun idx ↦ if idx = ⟨w₀, p₀⟩ then 2 else 0)
  let f₁ := edgeFlowMap twoLinkHomFFW O D (fun idx ↦ if idx = ⟨w₀, p₁⟩ then 2 else 0)
  have hf₀_mem : f₀ ∈ edgeFlowPolytope twoLinkHomFFW O D d := Set.mem_image_of_mem _ (hroute p₀)
  have hf₁_mem : f₁ ∈ edgeFlowPolytope twoLinkHomFFW O D d := Set.mem_image_of_mem _ (hroute p₁)
  let fCurr : EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) := (3 / 4 : ℝ) • f₀ + (1 / 4 : ℝ) • f₁
  have hfCurr_mem : fCurr ∈ edgeFlowPolytope twoLinkHomFFW O D d :=
    convex_edgeFlowPolytope O D d hf₀_mem hf₁_mem (by norm_num) (by norm_num) (by norm_num)
  have hf₀_e₀ : f₀ e₀ = 2 := by rw [hind]; simp [p₀, e₀]
  have hf₀_e₁ : f₀ e₁ = 0 := by rw [hind]; simp [p₀, e₁, a₀, a₁]
  have hf₁_e₀ : f₁ e₀ = 0 := by rw [hind]; simp [p₁, e₀, a₀, a₁]
  have hf₁_e₁ : f₁ e₁ = 2 := by rw [hind]; simp [p₁, e₁]
  have huniv : (Finset.univ : Finset (RoadEdge twoLinkHomFFW)) = {e₀, e₁} := by
    ext ⟨u, v, k, hu, hv⟩; subst hu; subst hv; fin_cases k <;> simp [e₀, e₁, a₀, a₁]
  have he_ne : e₀ ≠ e₁ := by simp [e₀, e₁, a₀, a₁]
  have hfCurr_e₀ : fCurr e₀ = 3 / 2 := by simp [fCurr, hf₀_e₀, hf₁_e₀]; norm_num
  have hfCurr_e₁ : fCurr e₁ = 1 / 2 := by simp [fCurr, hf₀_e₁, hf₁_e₁]; norm_num
  let g := bprTravelTime tBar fBar (15 / 100) (1 / 4) fCurr
  have hg_gt : g e₁ < g e₀ := by
    simp only [g, bprTravelTime_apply, tBar, fBar, hfCurr_e₀, hfCurr_e₁]
    exact strictMonoOn_bprEdgeCost zero_lt_one zero_lt_one (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num)
  let sFW : ℕ → EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) := fun i ↦ if i = 0 then f₀ else f₁
  have hsFW_mem : ∀ i, sFW i ∈ edgeFlowPolytope twoLinkHomFFW O D d := fun i ↦ by
    dsimp only [sFW]; split_ifs <;> [exact hf₀_mem; exact hf₁_mem]
  have hsFW1_min : IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) (edgeFlowPolytope twoLinkHomFFW O D d) (sFW 1) := by
    intro y hy
    change ⟪g, sFW 1⟫_ℝ ≤ ⟪g, y⟫_ℝ
    have hs1 : sFW 1 = f₁ := rfl
    rw [hs1, PiLp.inner_apply, PiLp.inner_apply, huniv, Finset.sum_pair he_ne,
      Finset.sum_pair he_ne]
    simp only [RCLike.inner_apply, conj_trivial, hf₁_e₀, hf₁_e₁]
    have hy0 : 0 ≤ y e₀ := edgeFlowPolytope_nonneg hy e₀
    have hy1 : y e₁ = 2 - y e₀ := by linarith [twoLink_flow_sum_eq_two y hy]
    have hprod : 0 ≤ y e₀ * (g e₀ - g e₁) := mul_nonneg hy0 (sub_nonneg.mpr hg_gt.le)
    rw [hy1]; linarith
  let μVec : ℕ → ℝ := fun _ ↦ 1 / 2
  let qLag : ℕ := fukushimaWindowLag 1 2
  let ν := fukushimaCandidateDir fCurr sFW μVec 1 qLag
  let w := sFW 1 - fCurr
  have hIcc : Finset.Icc (1 - qLag) 1 = {0, 1} := by decide
  have hν_e₀ : ν e₀ = -1 / 2 := by
    simp only [ν, fukushimaCandidateDir_def, fukushimaWeightedTarget_def, hIcc]
    rw [Finset.sum_pair zero_ne_one]
    simp [sFW, μVec, hf₀_e₀, hf₁_e₀, hfCurr_e₀]; norm_num
  have hν_e₁ : ν e₁ = 1 / 2 := by
    simp only [ν, fukushimaCandidateDir_def, fukushimaWeightedTarget_def, hIcc]
    rw [Finset.sum_pair zero_ne_one]
    simp [sFW, μVec, hf₀_e₁, hf₁_e₁, hfCurr_e₁]; norm_num
  have hw_e₀ : w e₀ = -3 / 2 := by simp [w, sFW, hf₁_e₀, hfCurr_e₀]; norm_num
  have hw_e₁ : w e₁ = 3 / 2 := by simp [w, sFW, hf₁_e₁, hfCurr_e₁]; norm_num
  have hν_ne_zero : ν ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) ↦ z e₀) h
    simp [hν_e₀] at this
  have hν_ne_w : ν ≠ w := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) ↦ z e₀) h
    linarith [hν_e₀, hw_e₀]
  have hw_eq_smul : w = (3 : ℝ) • ν := by
    ext e
    have he_mem : e ∈ ({e₀, e₁} : Finset (RoadEdge twoLinkHomFFW)) := huniv ▸ Finset.mem_univ e
    rcases Finset.mem_insert.mp he_mem with rfl | he1
    · simp [hw_e₀, hν_e₀]; norm_num
    · rw [Finset.mem_singleton.mp he1]; simp [hw_e₁, hν_e₁]; norm_num
  have hw_neg : ⟪g, w⟫_ℝ < 0 := by
    rw [PiLp.inner_apply, huniv, Finset.sum_pair he_ne]
    simp only [RCLike.inner_apply, conj_trivial, hw_e₀, hw_e₁]; linarith
  let dFFW := fukushimaDirection g ν w
  have hdFFW_eq_ν : dFFW = ν := by
    refine fukushimaDirection_of_le hν_ne_zero (fun h0 ↦ by simp [h0] at hw_neg) ?_
    rw [hw_eq_smul, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]
  have hdFFW_neg : ⟪g, dFFW⟫_ℝ < 0 := inner_fukushimaDirection_neg ν hw_neg
  have hμ_nonneg : ∀ i ∈ Finset.Icc (1 - qLag) 1, 0 ≤ μVec i := fun _ _ ↦ by norm_num [μVec]
  have hμ_sum : ∑ i ∈ Finset.Icc (1 - qLag) 1, μVec i = 1 := by
    rw [hIcc, Finset.sum_pair zero_ne_one]; norm_num [μVec]
  obtain ⟨γFFW, hγFFW_mem, hstepFFW_mem, hγFFW_min, -⟩ :=
    exists_fukushima_lineSearch_beckmannPotential (tBar := tBar) (ρ := 15 / 100) (μ := 1 / 4)
      hfBar (by norm_num) hfCurr_mem (hsFW_mem 1) hμ_nonneg hμ_sum (fun i _ ↦ hsFW_mem i)
  have hFFW_dec := fukushima_beckmannPotential_decrease_edgeFlowPolytope
    (fun e ↦ (htBar e).le) hfBar (by norm_num) (by norm_num) (by norm_num)
    hfCurr_mem (hsFW_mem 1) hμ_nonneg hμ_sum (fun i _ ↦ hsFW_mem i) hw_neg hγFFW_min
  let dWFFW := wffwDirection fCurr (wffwSmoothSeq (1 / 2) (sFW 0) sFW 1)
  have hdWFFW_e₀ : dWFFW e₀ = -1 / 2 := by
    simp [dWFFW, wffwDirection_def, wffwSmoothStep_def, sFW, hf₀_e₀, hf₁_e₀, hfCurr_e₀]; norm_num
  have hdWFFW_ne_zero : dWFFW ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) ↦ z e₀) h
    simp [hdWFFW_e₀] at this
  have hdWFFW_ne_w : dWFFW ≠ w := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (RoadEdge twoLinkHomFFW) ↦ z e₀) h
    linarith [hdWFFW_e₀, hw_e₀]
  obtain ⟨γWFFW, hγWFFW_mem, hstepWFFW_mem, hγWFFW_min, -⟩ :=
    exists_wffw_lineSearch_beckmannPotential (tBar := tBar) (ρ := 15 / 100) (μ := 1 / 4)
      hfBar (by norm_num) (W := 1 / 2) ⟨by norm_num, by norm_num⟩ hfCurr_mem (hsFW_mem 0)
      (fun j _ ↦ hsFW_mem j)
  exact ⟨twoLinkHomFFW, inferInstance, O, D, d, tBar, fBar, 15 / 100, 1 / 4, fCurr, sFW,
    rfl, rfl, htBar, hfBar, hfCurr_mem, hsFW_mem, hsFW1_min,
    hν_ne_zero, hν_ne_w, hdFFW_eq_ν, hdFFW_neg,
    ⟨γFFW, hγFFW_mem, hstepFFW_mem, hγFFW_min, hFFW_dec⟩,
    hdWFFW_ne_zero, hdWFFW_ne_w,
    ⟨γWFFW, hγWFFW_mem, hstepWFFW_mem, hγWFFW_min⟩⟩

end Witnesses

end Papers.arxiv_2403_04863
